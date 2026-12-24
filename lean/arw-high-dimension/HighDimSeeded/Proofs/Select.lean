/-
The selection of the frontier, without probability: the vertices which sit on no close relative
are thinned to a set which is pairwise far apart, and then one projection is chosen.
-/
import HighDimSeeded.Proofs.Shared.Close

set_option autoImplicit false

open Filter ArwMonotonicity ArwThreshold

namespace ArwHighDim.Seeded

variable {d : ℕ}

lemma Select_dist_comm (x y : Site d) : dist1 x y = dist1 y x := by
  unfold dist1
  exact Finset.sum_congr rfl fun i _ => by omega

/-- With unit steps a coordinate of the position is at most the generation. -/
lemma Select_coord (ω : Marks d) (hu : UnitSteps ω) (c : Fin d) :
    ∀ v : ℕ, (pos ω v c).natAbs ≤ gen v := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
    by_cases hv : v = 0
    · subst hv
      simp [pos]
    have hp : parent v < v := by unfold parent; omega
    have hg := Close_gen_parent hv
    have h1 : ((ω v).1 c).natAbs ≤ 1 := by
      refine le_trans ?_ (hu v)
      unfold dist1
      refine le_trans (by simp) (Finset.single_le_sum
        (f := fun i => ((ω v).1 i - (0 : Site d) i).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ c))
    have h2 := ih _ hp
    rw [Close_pos_succ ω hv, Pi.add_apply]
    omega

/-- A finite set with a symmetric relation of degree at most `Q` has a large independent set. -/
lemma Select_indep (G : Finset ℕ) (R : ℕ → ℕ → Prop) [DecidableRel R] (hsymm : ∀ a b, R a b → R b a)
    (hrefl : ∀ a, R a a) (Q : ℕ) (hQ : ∀ a ∈ G, (G.filter fun b => R b a).card ≤ Q) :
    ∃ I ⊆ G, (∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b) ∧ G.card ≤ I.card * Q := by
  set F := G.powerset.filter fun I => ∀ a ∈ I, ∀ b ∈ I, a ≠ b → ¬ R a b with hF
  obtain ⟨I, hI, hmax⟩ := F.exists_max_image Finset.card
    ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, by simp⟩⟩
  obtain ⟨hIG, hind⟩ := Finset.mem_filter.1 hI
  rw [Finset.mem_powerset] at hIG
  refine ⟨I, hIG, hind, ?_⟩
  have hcover : G ⊆ I.biUnion fun a => G.filter fun b => R b a := by
    intro b hb
    rw [Finset.mem_biUnion]
    by_contra hcon
    have hbI : b ∉ I := fun h => hcon ⟨b, h, Finset.mem_filter.2 ⟨hb, hrefl b⟩⟩
    have : insert b I ∈ F := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hb hIG), ?_⟩
      intro x hx y hy hxy h
      rcases Finset.mem_insert.1 hx with hx | hx <;> rcases Finset.mem_insert.1 hy with hy | hy
      · exact hxy (hx.trans hy.symm)
      · rw [hx] at h
        exact hcon ⟨y, hy, Finset.mem_filter.2 ⟨hb, h⟩⟩
      · rw [hy] at h
        exact hcon ⟨x, hx, Finset.mem_filter.2 ⟨hb, hsymm _ _ h⟩⟩
      · exact hind x hx y hy hxy h
    have := hmax _ this
    rw [Finset.card_insert_of_notMem hbI] at this
    omega
  exact (Finset.card_le_card hcover).trans (Finset.card_biUnion_le_card_mul _ _ Q fun a ha =>
    hQ a (hIG ha))

open scoped Classical in
theorem SelectStmt_holds : SelectStmt := by
  intro k h _ _ hh
  have hQ0 : 0 < Qh h := by unfold Qh; omega
  refine ⟨1 / (18 * (Qh h : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (2 ^ h)] with d hd ω hunit hup hfar hnear
  set g := stopT k h ω + h with hg
  set D := 2 * d with hD
  have hh1 : h + 1 ≤ 2 ^ h := Nat.lt_two_pow_self
  have hD2 : 2 ≤ D := by omega
  have hpow : ∀ n, 1 ≤ n → D ≤ D ^ n := fun n hn => Nat.le_self_pow (by omega) D
  have hDa : 2 * h + 1 ≤ D ^ a₀ k := le_trans (by omega) (hpow _ (by unfold a₀; omega))
  have hstop : stopT k h ω ≤ D ^ a₀ k := by
    unfold stopT
    exact Nat.find_le (Or.inr (Or.inr rfl))
  have hNg_two : ∀ j, Ng ω j ≤ 2 ^ j := fun j => by
    unfold Ng
    exact (Finset.card_filter_le _ _).trans (Close_card_genSet j).le
  have hsmall : ∀ j < g, Ng ω j ≤ D ^ m₀ k := by
    intro j hj
    by_cases hjh : j < h
    · refine (hNg_two j).trans ((Nat.pow_le_pow_right two_pos hjh.le).trans ?_)
      exact le_trans (by omega) (hpow _ (by unfold m₀; omega))
    · have hlt : j - h < stopT k h ω := by omega
      unfold stopT at hlt
      have := Nat.find_min _ hlt
      rw [show j - h + h = j by omega] at this
      rw [not_or, not_or] at this
      exact (not_le.1 this.2.1).le
  -- far vertices are close relatives
  set S := Sh h with hS
  set K := ∑ j ∈ Finset.range (8 * S + 1), 3 ^ j with hK
  have hKQ : K ≤ Qh h := by
    unfold Qh
    rw [← hS, ← hK]
    omega
  set G : Finset ℕ := (genSet g).filter fun v => Alive true ⊤ ω v ∧ ¬ NearHit h g ω v with hG
  have hGmem : ∀ v ∈ G, gen v = g ∧ Alive true ⊤ ω v ∧ ¬ NearHit h g ω v := fun v hv => by
    obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
    exact ⟨(Close_mem_genSet v g).1 h1, h2⟩
  have hclose : ∀ v ∈ G, ∀ u, gen u ≤ g → Alive true ⊤ ω u → dist1 (pos ω u) (pos ω v) ≤ S →
      Close (8 * S) u v := by
    intro v hv u hu hau hdist
    obtain ⟨hgv, hav, -⟩ := hGmem v hv
    by_contra hcl
    exact hfar ⟨g, show g ≤ D ^ a₀ k + h by omega, hsmall, u, v, hgv, hu, hau, hav, hcl, hdist⟩
  have hGcard : D ^ m₀ k ≤ 2 * G.card := by
    have hsplit : G.card + nearCount h g ω = Ng ω g := by
      unfold nearCount Ng
      have := Finset.card_filter_add_card_filter_not
        (s := (genSet g).filter fun v => Alive true ⊤ ω v) (fun v => NearHit h g ω v)
      rw [Finset.filter_filter, Finset.filter_filter] at this
      rw [hG, add_comm]
      exact this
    have hup' : D ^ m₀ k ≤ Ng ω g := hup
    omega
  -- the thinning
  have hdeg : ∀ a ∈ G, (G.filter fun b => dist1 (pos ω b) (pos ω a) ≤ S).card ≤ Qh h := by
    intro a ha
    have hsub : (G.filter fun b => dist1 (pos ω b) (pos ω a) ≤ S) ⊆ Close_ball (8 * S) a := by
      intro b hb
      obtain ⟨hbG, hbd⟩ := Finset.mem_filter.1 hb
      obtain ⟨hgb, hab, -⟩ := hGmem b hbG
      exact Close_mem_ball (hclose a ha b hgb.le hab hbd)
    exact (Finset.card_le_card hsub).trans ((Close_card_ball _ _).trans hKQ)
  obtain ⟨I, hIG, hind, hIcard⟩ := Select_indep G (fun a b => dist1 (pos ω a) (pos ω b) ≤ S)
    (fun a b hab => by rwa [Select_dist_comm])
    (fun a => by simp [dist1]) (Qh h) hdeg
  -- the projection
  have hd2 : 2 ≤ d := by
    have : 2 ^ 1 ≤ 2 ^ h := Nat.pow_le_pow_right two_pos (by omega)
    omega
  set T : Finset (ℤ × ℤ) := Finset.Icc (-(g : ℤ)) g ×ˢ Finset.Icc (-(g : ℤ)) g with hT
  set f : ℕ → ℤ × ℤ := fun j => (pos ω j ⟨0, by omega⟩, pos ω j ⟨1, by omega⟩) with hf
  have hmaps : ∀ j ∈ I, f j ∈ T := by
    intro j hj
    have hgj := (hGmem j (hIG hj)).1
    have h0 := Select_coord ω hunit ⟨0, by omega⟩ j
    have h1 := Select_coord ω hunit ⟨1, by omega⟩ j
    rw [hgj] at h0 h1
    simp only [hT, hf, Finset.mem_product, Finset.mem_Icc]
    omega
  have hTne : T.Nonempty := ⟨(0, 0), by simp [hT]⟩
  obtain ⟨y, -, hy⟩ := T.exists_max_image (fun y => (I.filter fun j => f j = y).card) hTne
  set E : Finset ℕ := I.filter fun j => f j = y with hE
  have hIE : I.card ≤ T.card * E.card := by
    rw [Finset.card_eq_sum_card_fiberwise hmaps]
    exact Finset.sum_le_card_nsmul _ _ _ hy
  have hTcard : T.card ≤ 9 * D ^ (2 * a₀ k) := by
    have h1 : T.card = (2 * g + 1) * (2 * g + 1) := by
      rw [hT, Finset.card_product, Int.card_Icc,
        show ((g : ℤ) + 1 - -(g : ℤ)).toNat = 2 * g + 1 by omega]
    have h2 : 2 * g + 1 ≤ 3 * D ^ a₀ k := by omega
    rw [h1, two_mul (a₀ k), pow_add]
    calc (2 * g + 1) * (2 * g + 1) ≤ (3 * D ^ a₀ k) * (3 * D ^ a₀ k) := Nat.mul_le_mul h2 h2
      _ = 9 * (D ^ a₀ k * D ^ a₀ k) := by ring
  have hcount : D ^ (m₀ k - 2 * a₀ k) ≤ 18 * Qh h * E.card := by
    have h1 : D ^ m₀ k ≤ (18 * Qh h * E.card) * D ^ (2 * a₀ k) := by
      calc D ^ m₀ k ≤ 2 * G.card := hGcard
        _ ≤ 2 * (I.card * Qh h) := Nat.mul_le_mul_left 2 hIcard
        _ ≤ 2 * ((9 * D ^ (2 * a₀ k) * E.card) * Qh h) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _
              (hIE.trans (Nat.mul_le_mul_right _ hTcard)))
        _ = (18 * Qh h * E.card) * D ^ (2 * a₀ k) := by ring
    have h2 : D ^ m₀ k = D ^ (m₀ k - 2 * a₀ k) * D ^ (2 * a₀ k) := by
      rw [← pow_add]
      congr 1
      unfold m₀ a₀
      omega
    rw [h2] at h1
    exact Nat.le_of_mul_le_mul_right h1 (pow_pos (by omega) _)
  -- the conclusion
  have hused : ∀ i, i < 2 ^ g - 1 → gen i < g := fun i hi => (VStep.gen_lt_iff i g).1 hi
  unfold GoodFrontier
  simp only [← hg]
  refine ⟨E, ((y.1 : ℝ), (y.2 : ℝ)), ?_, ?_, ?_, ?_, ?_⟩
  · intro j hj
    obtain ⟨hjI, hjy⟩ := Finset.mem_filter.1 hj
    obtain ⟨hgj, haj, hnj⟩ := hGmem j (hIG hjI)
    refine ⟨(Close_mem_genSet j g).2 hgj, haj, ?_, ?_⟩
    · rintro ⟨i, hi, hai, hp⟩
      have hgi := hused i hi
      refine hnj ⟨i, ?_, hgi.le, hai, ?_, hp⟩
      · rintro rfl
        omega
      · refine hclose j (hIG hjI) i hgi.le hai ?_
        rw [hp]
        simp [dist1]
    · rw [← hjy]
      simp [proj2, hd2, hf]
  · intro i hi j hj hij
    exact not_le.1 (hind i (Finset.mem_filter.1 hi).1 j (Finset.mem_filter.1 hj).1 hij)
  · intro j hj
    have hjG := hIG (Finset.mem_filter.1 hj).1
    have hsub : {x | x ∈ {x | ∃ i < 2 ^ g - 1, Alive true ⊤ ω i ∧ pos ω i = x} ∧
          dist1 (pos ω j) x ≤ Hh h}
        ⊆ (((Close_ball (8 * S) j).image (pos ω) : Finset (Site d)) : Set (Site d)) := by
      rintro x ⟨⟨i, hi, hai, rfl⟩, hdist⟩
      rw [Finset.coe_image]
      refine ⟨i, Close_mem_ball (hclose j hjG i (hused i hi).le hai ?_), rfl⟩
      rw [Select_dist_comm]
      refine hdist.trans ?_
      rw [hS]
      unfold Sh
      omega
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast Finset.card_image_le.trans ((Close_card_ball _ _).trans hKQ)
  · have h1 : ((D : ℝ)) ^ (m₀ k - 2 * a₀ k) ≤ 18 * (Qh h : ℝ) * (E.card : ℝ) := by
      exact_mod_cast hcount
    have h2 : (2 * (d : ℝ)) = (D : ℝ) := by rw [hD]; push_cast; ring
    rw [h2, div_mul_eq_mul_div, one_mul, div_le_iff₀ (by
      have : (0 : ℝ) < Qh h := by exact_mod_cast hQ0
      positivity)]
    linarith
  · set U : Finset (Site d) := (Finset.range g).biUnion fun j =>
      ((genSet j).filter fun i => Alive true ⊤ ω i).image (pos ω) with hU
    have hsub : {x | ∃ i < 2 ^ g - 1, Alive true ⊤ ω i ∧ pos ω i = x} ⊆ (U : Set (Site d)) := by
      rintro x ⟨i, hi, hai, rfl⟩
      rw [hU, Finset.mem_coe, Finset.mem_biUnion]
      exact ⟨gen i, Finset.mem_range.2 (hused i hi), Finset.mem_image.2
        ⟨i, Finset.mem_filter.2 ⟨(Close_mem_genSet i _).2 rfl, hai⟩, rfl⟩⟩
    have hUcard : U.card ≤ g * D ^ m₀ k := by
      refine le_trans (Finset.card_biUnion_le_card_mul _ _ (D ^ m₀ k) fun j hj => ?_) (by simp)
      refine Finset.card_image_le.trans ?_
      have := hsmall j (Finset.mem_range.1 hj)
      unfold Ng at this
      exact this
    refine lt_of_le_of_lt (Set.ncard_le_ncard hsub U.finite_toSet) ?_
    rw [Set.ncard_coe_finset]
    refine lt_of_le_of_lt hUcard ?_
    have h1 : g ≤ D ^ (a₀ k + 1) := by
      rw [pow_succ]
      have := Nat.mul_le_mul_left (D ^ a₀ k) hD2
      omega
    refine lt_of_le_of_lt (Nat.mul_le_mul_right _ h1) ?_
    rw [← pow_add]
    refine Nat.pow_lt_pow_right (by omega) ?_
    unfold a₀ m₀ Bk
    omega

end ArwHighDim.Seeded
