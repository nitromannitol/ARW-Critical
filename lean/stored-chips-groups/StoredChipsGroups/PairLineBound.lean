import PairedD1.Headline
import StoredChipsGroups.Claims
import Thermodynamic.Sandpile.Statements

/-!
The line (M l.67-71, S l.455). An interval of `m` sites has `m` sites, and the cyclic rule of `2`
has a power saving in the variance on every interval: with one chip to a group and two groups to a
toppling the groups are the sandpile with two chips, so the stationary law of the cyclic rule is one
of that sandpile. The bound on every interval for that sandpile is the hypothesis
`ArwPaired.EveryInterval`, which is proved in the folder `arw-paired-d1`.
-/

namespace StoredChips.Groups

/-- A uniform choice stays uniform under a bijection. -/
lemma uniform_map_equiv {α β : Type*} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) : (PMF.uniformOfFintype α).map e = PMF.uniformOfFintype β := by
  classical
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b)]
  · simp [Fintype.card_congr e]
  · intro a ha
    have : b ≠ e a := fun h => ha (by rw [h, e.symm_apply_apply])
    simp [this]

/-- With `q = 1` and `a = 2` a toppling of the groups is a toppling of the sandpile. -/
lemma topple_one_two {d : ℕ} {V : Finset (Site d)} (η : V → ℕ) (i : V)
    (k : Fin 2 → Fin d × Bool) :
    topple 1 2 η i k = ArwThermodynamic.Sandpile.topple i (k 0) (k 1) η := by
  funext x
  have h : ∀ b, (neighbour (i : Site d) b = (x : Site d))
      = ((x : Site d) = ArwMonotonicity.nbr (i : Site d) b) := fun b => propext eq_comm
  simp only [topple, ArwThermodynamic.Sandpile.topple, ArwThermodynamic.Sandpile.send,
    Finset.card_filter, Fin.sum_univ_two, one_mul, h, add_assoc]

/-- One step of the groups with `q = 1` and `a = 2` is one step of the sandpile. -/
lemma step_one_two {d : ℕ} [NeZero d] {V : Finset (Site d)} (η : V → ℕ) :
    step 1 2 η = ArwThermodynamic.Sandpile.step η := by
  classical
  unfold step ArwThermodynamic.Sandpile.step
  by_cases h : ∃ i, 2 ≤ η i
  · have h' : ∃ i, 1 * 2 ≤ η i := h
    rw [dite_eq_left h', dite_eq_left h]
    have hc : h'.choose = h.choose := rfl
    rw [hc, ← uniform_map_equiv (finTwoArrowEquiv (Fin d × Bool)), PMF.map_comp]
    exact congrArg (fun f => PMF.map f _) (funext fun k => topple_one_two η _ k)
  · have h' : ¬ ∃ i, 1 * 2 ≤ η i := h
    rw [dite_eq_right h', dite_eq_right h]

/-- The runs agree. -/
lemma run_one_two {d : ℕ} [NeZero d] {V : Finset (Site d)} (t : ℕ) :
    ∀ η : V → ℕ, run 1 2 t η = ArwThermodynamic.Sandpile.run t η := by
  induction t with
  | zero => intro η; rfl
  | succ t ih =>
    intro η
    show (step 1 2 η).bind (run 1 2 t) = (ArwThermodynamic.Sandpile.step η).bind _
    rw [step_one_two]
    exact congrArg _ (funext ih)

/-- Occupation patterns and heights of the cyclic rule of `2`. -/
def bits (V : Finset (Site 1)) : (V → Bool) ≃ Heights (cyc 2 le_rfl) V :=
  Equiv.piCongrRight fun _ => (finTwoEquiv.symm : Bool ≃ Fin 2)

lemma val_bits (V : Finset (Site 1)) (y : V → Bool) (i : V) :
    (bits V y i : ℕ) = ArwThermodynamic.Sandpile.conf y i := by
  show ((finTwoEquiv.symm (y i) : Fin 2) : ℕ) = if y i then 1 else 0
  cases y i <;> rfl

/-- By `EndLaws` the sandpile ends as the cyclic rule of `2` does. -/
lemma ends_bits (h2 : EndLaws) (V : Finset (Site 1)) (x y : V → Bool) (i : V) :
    ArwThermodynamic.Sandpile.ends (ArwThermodynamic.Sandpile.conf x + Pi.single i 1) y
      = StoredChips.ends (bits V x, Pi.single i 1) (bits V y) := by
  have h := h2 1 2 le_rfl 1 le_rfl V (bits V x, Pi.single i 1) (fun _ => 0) (bits V y)
    (fun _ => 0)
  rw [ite_eq_left rfl] at h
  rw [← h]
  have hin : (fun j => 1 * ((((bits V x, (Pi.single i 1 : V → ℕ)).1 j : ℕ))
          + (bits V x, (Pi.single i 1 : V → ℕ)).2 j) + ((0 : Fin 1) : ℕ))
      = ArwThermodynamic.Sandpile.conf x + Pi.single i 1 := by
    funext j
    simp [val_bits]
  have hout : val (join (q := 1) le_rfl (bits V y) fun _ => 0)
      = ArwThermodynamic.Sandpile.conf y := by
    funext j
    show 1 * (bits V y j : ℕ) + ((0 : Fin 1) : ℕ) = _
    simp [val_bits]
  rw [hin, hout]
  unfold ArwThermodynamic.Sandpile.ends ends
  simp only [run_one_two]

/-- A stationary law of the cyclic rule of `2` on `W` is one of the sandpile on `V = W`, with the
same variance of the number of particles in `I`. -/
lemma line_transfer (h2 : EndLaws) {V W : Finset (Site 1)} (hVW : V = W) (I : Finset (Site 1))
    (J : Finset W) (hJ : J = Finset.univ.filter fun i : W => (i : Site 1) ∈ I)
    (p0 : Heights (cyc 2 le_rfl) W → ℝ) (hp0 : StoredChips.IsStationary p0) :
    ∃ p : (V → Bool) → ℝ, ArwThermodynamic.Sandpile.IsStationary p ∧
      var p0 (chips J) = ∑ y, p y * ((ArwHyper.countIn V I y : ℝ)
        - ∑ y', p y' * (ArwHyper.countIn V I y' : ℝ)) ^ 2 := by
  subst hVW
  obtain ⟨hnn, hsum, hdr⟩ := hp0
  refine ⟨fun y => p0 (bits V y), ⟨fun y => hnn _, ?_, ?_⟩, ?_⟩
  · rw [← hsum]
    exact Equiv.sum_comp (bits V) p0
  · funext y
    refine Eq.trans ?_ (congrFun hdr (bits V y))
    unfold ArwThermodynamic.Sandpile.driven StoredChips.driven
    refine congrArg (fun a : ℝ => a / (V.card : ℝ)) (Finset.sum_congr rfl fun i _ => ?_)
    rw [← Equiv.sum_comp (bits V)]
    exact Finset.sum_congr rfl fun x _ => by rw [ends_bits h2]
  · have hc : ∀ y : V → Bool, chips J (bits V y) = (ArwHyper.countIn V I y : ℝ) := by
      intro y
      have h1 : ∀ i : V, (((bits V y i : ℕ)) : ℝ) = if y i = true then 1 else 0 := by
        intro i
        rw [val_bits]
        unfold ArwThermodynamic.Sandpile.conf
        split_ifs <;> simp
      unfold chips ArwHyper.countIn
      rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_boole, hJ, Finset.filter_filter]
    have hm : mean p0 (chips J)
        = ∑ y, p0 (bits V y) * (ArwHyper.countIn V I y : ℝ) := by
      unfold mean
      rw [← Equiv.sum_comp (bits V)]
      exact Finset.sum_congr rfl fun y _ => by rw [hc]
    unfold var
    rw [← Equiv.sum_comp (bits V)]
    exact Finset.sum_congr rfl fun y _ => by rw [hc, hm]

/-- The integer interval of the line library is a cube of side `m` on the line. -/
lemma seg_eq_cube (s : ℤ) (m : ℕ) : ArwHyper.seg s m = cube (fun _ : Fin 1 => s) m := by
  ext z
  simp only [ArwHyper.seg, cube, Finset.mem_map, Fintype.mem_piFinset, Fin.forall_fin_one]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ha
  · intro h
    exact ⟨z 0, h, funext fun i => congrArg z (Subsingleton.elim 0 i)⟩

theorem pairLineBound : ArwPaired.EveryInterval → EndLaws → OneChipAdded → PairLineBound := by
  intro hline h2 _
  refine ⟨fun n m s hs hsm => ?_, ?_⟩
  · have hmap : (interval n s m).map (Function.Embedding.subtype _)
        = cube (fun _ : Fin 1 => s) m := by
      ext z
      simp only [interval, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.subtype_apply]
      constructor
      · rintro ⟨i, hi, rfl⟩
        exact hi
      · intro hz
        have hz' : z ∈ line n := by
          simp only [line, cube, Fintype.mem_piFinset, Fin.forall_fin_one, Finset.mem_Ico]
            at hz ⊢
          omega
        exact ⟨⟨z, hz'⟩, hz, rfl⟩
    rw [← Finset.card_map (Function.Embedding.subtype _), hmap]
    simp [cube, Fintype.card_piFinset]
  · obtain ⟨β, c, C, hβ, hβ2, -, hC, h⟩ := hline
    refine ⟨β, C, hβ, hβ2, hC, fun n m s hm hs hsm p0 hp0 => ?_⟩
    have hJ : interval n s m
        = Finset.univ.filter fun i : line n => (i : Site 1) ∈ ArwHyper.seg s m := by
      unfold interval
      rw [seg_eq_cube]
    obtain ⟨p, hp, hvar⟩ := line_transfer h2 (seg_eq_cube 1 n) (ArwHyper.seg s m)
      (interval n s m) hJ p0 hp0
    refine le_trans (le_of_eq ?_) (h n m s hm hs hsm p hp).2
    unfold ArwPaired.varP ArwPaired.meanP
    convert hvar
    all_goals rfl

end StoredChips.Groups
