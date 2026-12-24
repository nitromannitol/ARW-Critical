/-
Monotonicity of the jump counts in the domain and in the input (`spread.tex`, l.52): a legal list
stays legal when particles are added, for the order in which a sleeping particle lies between no
particle and one active particle.
-/
import Spread.Pieces

open MeasureTheory ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped NNReal ENNReal Classical

namespace ArwSpread

/-- The order of the site states: empty, asleep, one active, two active, and so on. -/
private def rank : Option ℕ → ℕ
  | none => 1
  | some 0 => 0
  | some (n + 1) => n + 2

private lemma actives_rank {a b : Option ℕ} (h : rank a ≤ rank b) : actives a ≤ actives b := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [rank, actives] at h ⊢; omega

private lemma sleepTry_rank {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (sleepTry a) ≤ rank (sleepTry b) := by
  rcases a with _ | _ | _ | a <;> rcases b with _ | _ | _ | b <;>
    simp [rank, sleepTry] at h ⊢; omega

private lemma arrive_rank {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (arrive a) ≤ rank (arrive b) := by
  rcases a with _ | _ | a <;> rcases b with _ | _ | b <;> simp [rank, arrive] at h ⊢; omega

private lemma leave_rank {a b : Option ℕ} (h : rank a ≤ rank b) :
    rank (some (actives a - 1)) ≤ rank (some (actives b - 1)) := by
  have := actives_rank h
  have key : ∀ m n : ℕ, m ≤ n → rank (some m) ≤ rank (some n) := by
    intro m n hmn
    rcases m with _ | m <;> rcases n with _ | n <;> simp [rank] <;> omega
  exact key _ _ (by omega)

private lemma useInstr_rank {d : ℕ} (V : Finset (Site d)) {x : Site d} (hx : x ∈ V) (ins : Instr d)
    {η η' : Site d → Option ℕ} (h : ∀ y ∈ V, rank (η y) ≤ rank (η' y)) :
    ∀ y ∈ V, rank (useInstr d x ins η y) ≤ rank (useInstr d x ins η' y) := by
  intro y hy
  rcases ins with _ | p
  · simp only [useInstr, Function.update_apply]
    split
    · exact sleepTry_rank (h x hx)
    · exact h y hy
  · simp only [useInstr, Function.update_apply]
    by_cases h1 : y = nbr x p
    · rw [ite_eq_left h1, ite_eq_left h1]
      refine arrive_rank ?_
      split
      · exact leave_rank (h x hx)
      · exact h _ (h1 ▸ hy)
    · rw [ite_eq_right h1, ite_eq_right h1]
      split
      · exact leave_rank (h x hx)
      · exact h y hy

/-- Two runs of one list: the same instructions are used, and the states stay ordered on `V`. -/
private lemma run_rank {d : ℕ} (V : Finset (Site d)) (ins : Site d → ℕ → Instr d)
    (h h' : Site d → ℕ) (l : List (Site d)) (hl : ∀ x ∈ l, x ∈ V) :
    ∀ s s' : (Site d → Option ℕ) × (Site d → ℕ), s.2 = s'.2 →
      (∀ y ∈ V, rank (s.1 y) ≤ rank (s'.1 y)) →
      ∀ y ∈ V, rank ((l.foldl (toppleAt d (h, ins)) s).1 y)
        ≤ rank ((l.foldl (toppleAt d (h', ins)) s').1 y) := by
  induction l with
  | nil => exact fun s s' _ hs => hs
  | cons x l ih =>
    intro s s' h2 hs
    refine ih (fun z hz => hl z (List.mem_cons_of_mem _ hz)) _ _ ?_ ?_
    · simp [toppleAt, h2]
    · intro y hy
      simp only [toppleAt, h2]
      exact useInstr_rank V (hl x List.mem_cons_self) _ hs y hy

private lemma legal_input {d : ℕ} {V W : Finset (Site d)} (hVW : V ⊆ W) {h h' : Site d → ℕ}
    (hh : ∀ y ∈ V, h y ≤ h' y) {ins : Site d → ℕ → Instr d} {l : List (Site d)}
    (hl : Legal d V (h, ins) l) : Legal d W (h', ins) l := by
  intro k hk
  refine ⟨hVW (hl k hk).1, (hl k hk).2.trans_le (actives_rank ?_)⟩
  unfold runList
  refine run_rank V ins h h' (l.take k) (fun x hx => ?_) (fun x => some (h x), fun _ => 0)
    (fun x => some (h' x), fun _ => 0) rfl (fun y hy => ?_) _ (hl k hk).1
  · obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.1 (List.mem_of_mem_take hx)
    exact (hl j hj).1
  · have key : ∀ m n : ℕ, m ≤ n → rank (some m) ≤ rank (some n) := by
      intro m n hmn
      rcases m with _ | m <;> rcases n with _ | n <;> simp [rank] <;> omega
    exact key _ _ (hh y hy)

theorem JumpsMono_holds : JumpsMono := by
  intro d V W h h' ins hVW hh x
  have hodo : odoV d V (h, ins) x ≤ odoV d W (h', ins) x :=
    iSup₂_le fun l hl =>
      le_iSup₂_of_le (f := fun l (_ : Legal d W (h', ins) l) => (l.count x : ℕ∞)) l
        (legal_input hVW hh hl) le_rfl
  refine ⟨hodo, ?_⟩
  unfold jumpsV
  by_cases htop : odoV d W (h', ins) x = ⊤
  · simp [htop]
  have htop' : odoV d V (h, ins) x ≠ ⊤ := ne_top_of_le_ne_top htop hodo
  rw [ite_eq_right htop, ite_eq_right htop']
  have := ENat.toNat_le_toNat hodo htop
  exact_mod_cast Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 this))

end ArwSpread
