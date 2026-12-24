import HighDimSeeded.Lower.Pieces2
import HighDimSeeded.Lower.Proofs.Shared.LevelList
import HighDimSeeded.Proofs.LeastW
import HighDimSeeded.Proofs.StabExists

/-!
# Releasing a held particle gives the outcome without it (o.116-122 (iii))

The release is a legal list of topplings which extends a stabilizing list with `j` held. Legal
lists with `S` held are bounded by a stabilizing one, so the release ends, and then least action
identifies its result.
-/

namespace ArwHighDim.Seeded.Lower

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

section

variable {V : Type} [DecidableEq V] {d : ℕ} {nxt : V → Fin d × Bool → V} {H : Set V}
  {κ : KEnvV V d} {s0 : Conf V × (V → ℕ)} {B : ℕ}

/-- If the legal lists from `s0` are bounded, the topplings of a site stop. -/
private lemma stop_of_bound (hB : ∀ l, LegalFrom nxt H κ s0 l → l.length ≤ B)
    {s : Conf V × (V → ℕ)} {pend l : List V} (y : V) (h : LevelRep nxt H κ s0 s pend l) :
    ∃ m, actives (((emitW nxt κ y)^[m] (s, [])).1.1 y) ≤ keepsW H y := by
  by_contra hc
  rw [not_exists] at hc
  have key : ∀ m, LevelRep nxt H κ s0 ((emitW nxt κ y)^[m] (s, [])).1
      (pend ++ ((emitW nxt κ y)^[m] (s, [])).2) (l ++ List.replicate m y) := by
    intro m
    induction m with
    | zero => simpa using h
    | succ m ih =>
      rw [Function.iterate_succ_apply', List.replicate_succ', ← List.append_assoc]
      exact (emitW_rep nxt H κ y _ ih (not_le.1 (hc m))).1
  have := hB _ (key (B + 1)).1
  rw [List.length_append, List.length_replicate] at this
  omega

/-- One generation of deliveries leaves every site with no more than it may keep. -/
private lemma fold_stable (hB : ∀ l, LegalFrom nxt H κ s0 l → l.length ≤ B) (todo : List V)
    (s : Conf V × (V → ℕ)) (out l : List V) (h : LevelRep nxt H κ s0 s (todo ++ out) l)
    (hs : ∀ x, actives (s.1 x) ≤ keepsW H x) (x : V) :
    actives ((todo.foldl (deliverW nxt κ H) (s, out)).1.1 x) ≤ keepsW H x := by
  induction todo generalizing s out l with
  | nil => exact hs x
  | cons y todo ih =>
    set s' : Conf V × (V → ℕ) := (Function.update s.1 y (arrive (s.1 y)), s.2) with hs'
    have h' : LevelRep nxt H κ s0 s' (todo ++ out) l := by
      refine ⟨h.1, h.2.trans (Prod.ext (funext fun z => ?_) rfl)⟩
      rcases eq_or_ne z y with rfl | hz
      · simp only [hs', Function.update_self, List.cons_append, List.count_cons_self]
        rw [Function.iterate_succ_apply]
      · simp only [hs', Function.update_of_ne hz, List.cons_append,
          List.count_cons_of_ne (Ne.symm hz)]
    obtain ⟨l1, h1, -, -⟩ := localW_rep nxt H κ y h'
    have h1' : LevelRep nxt H κ s0 (localW nxt κ H y s').1
        (todo ++ (out ++ (localW nxt κ H y s').2)) (l ++ l1) := by
      rw [← List.append_assoc]; exact h1
    refine ih _ _ _ h1' fun z => ?_
    exact localW_stable nxt H κ y s' (stop_of_bound hB y h')
      (fun w hw => by simp only [hs', Function.update_of_ne hw]; exact hs w) z

/-- The release of `j` from the state `s`, reached by the legal list `l0`: at every depth it is a
legal list, every site is left with no more than it may keep, a depth with pending particles has
used at least that many topplings, and a site which never gets a delivery is not touched. -/
private lemma release_inv (hB : ∀ l, LegalFrom nxt H κ s0 l → l.length ≤ B) (j : V)
    (s : Conf V × (V → ℕ)) (l0 : List V) (h0 : LevelRep nxt H κ s0 s [] l0)
    (hs : ∀ x ≠ j, actives (s.1 x) ≤ keepsW H x) (k : ℕ) :
    ∃ L, LevelRep nxt H κ s0 (levelW nxt κ H j s k).1 (levelW nxt κ H j s k).2 (l0 ++ L) ∧
      (∀ x, actives ((levelW nxt κ H j s k).1.1 x) ≤ keepsW H x) ∧
      ((levelW nxt κ H j s k).2 ≠ [] → k ≤ L.length) ∧
      ∀ x ≠ j, (∀ i, x ∉ (levelW nxt κ H j s i).2) →
        x ∉ L ∧ (levelW nxt κ H j s k).1.1 x = s.1 x := by
  induction k with
  | zero =>
    obtain ⟨L, h1, hy, -⟩ := localW_rep nxt H κ j h0
    refine ⟨L, by simpa [levelW] using h1, fun x => ?_, fun _ => Nat.zero_le _,
      fun x hx _ => ⟨fun hm => hx (hy x hm), ?_⟩⟩
    · exact localW_stable nxt H κ j s (stop_of_bound hB j h0) hs x
    · exact localW_apply_of_ne nxt H κ j s hx
  | succ k ih =>
    obtain ⟨L, h1, hst, hlen, hfar⟩ := ih
    have h1' : LevelRep nxt H κ s0 (levelW nxt κ H j s k).1
        ((levelW nxt κ H j s k).2 ++ []) (l0 ++ L) := by simpa using h1
    obtain ⟨L', h2, hmem, hl2⟩ := foldW_rep nxt H κ _ _ _ _ h1'
    have hnext : levelW nxt κ H j s (k + 1) =
        (levelW nxt κ H j s k).2.foldl (deliverW nxt κ H) ((levelW nxt κ H j s k).1, []) := rfl
    refine ⟨L ++ L', ?_, ?_, ?_, fun x hx hn => ?_⟩
    · rw [hnext, ← List.append_assoc]; exact h2
    · rw [hnext]; exact fold_stable hB _ _ _ _ h1' hst
    · rw [hnext]
      intro hne
      have hk : (levelW nxt κ H j s k).2 ≠ [] := by
        intro h; rw [h] at hne; exact hne rfl
      have h3 := List.length_pos_of_ne_nil hne
      rw [List.length_nil, Nat.zero_add] at hl2
      rw [List.length_append]
      have := hlen hk
      omega
    · obtain ⟨h4, h5⟩ := hfar x hx hn
      refine ⟨fun hm => ?_, ?_⟩
      · rcases List.mem_append.1 hm with hm | hm
        · exact h4 hm
        · exact hn k (hmem x hm)
      · rw [hnext, foldW_apply_of_notMem nxt H κ _ _ (hn k)]; exact h5

end

theorem AbelStmt_holds : AbelStmt := by
  intro d n lam r p hd hlam hr hp α S j hj
  filter_upwards [StabExistsStmt_holds (Torus d n) d tstep lam r p hd hlam hr hp Set.univ
      (↑S : Set (Torus d n)) α,
    StabExistsStmt_holds (Torus d n) d tstep lam r p hd hlam hr hp Set.univ
      (↑(insert j S) : Set (Torus d n)) α] with κ ⟨l, hl, hls⟩ ⟨l0, hl0, hl0s⟩
  set H : Set (Torus d n) := ↑S with hH
  set H' : Set (Torus d n) := ↑(insert j S) with hH'
  have hmem : ∀ x, x ∈ H' ↔ x = j ∨ x ∈ H := fun x => by
    rw [hH, hH', Finset.coe_insert, Set.mem_insert_iff]
  have hkeep : ∀ x, keepsW H x ≤ keepsW H' x := fun x => by
    unfold keepsW
    by_cases h : x ∈ H
    · rw [ite_eq_left h, ite_eq_left ((hmem x).2 (Or.inr h))]
    · rw [ite_eq_right h]; exact Nat.zero_le _
  have hkeep' : ∀ x ≠ j, keepsW H' x = keepsW H x := fun x hx => by
    have h : x ∈ H' ↔ x ∈ H := by rw [hmem x, or_iff_right hx]
    unfold keepsW
    by_cases h' : x ∈ H
    · rw [ite_eq_left h', ite_eq_left (h.2 h')]
    · rw [ite_eq_right h', ite_eq_right (mt h.1 h')]
  have hmono : ∀ l', LegalW tstep Set.univ H' α κ l' → LegalW tstep Set.univ H α κ l' :=
    fun l' h k hk => ⟨(h k hk).1, lt_of_le_of_lt (hkeep _) (h k hk).2⟩
  have W := LeastWStmt_holds (Torus d n) d tstep Set.univ H α κ
  have W' := LeastWStmt_holds (Torus d n) d tstep Set.univ H' α κ
  obtain ⟨-, hR', hV'⟩ := W' l0 hl0 hl0s
  refine ⟨fun hnv => ?_, fun hv => ?_⟩
  · have hj0 : actives ((runListK tstep α κ l0).1 j) = 0 := by
      by_contra hc
      exact hnv ((hV' j).2 ⟨Set.mem_univ _, l0.length, le_rfl,
        by rw [List.take_length]; exact Nat.pos_of_ne_zero hc⟩)
    have hst : StableW tstep Set.univ H α κ l0 := fun x hx => by
      rcases eq_or_ne x j with rfl | hxj
      · rw [hj0]; exact Nat.zero_le _
      · rw [← hkeep' x hxj]; exact hl0s x hx
    obtain ⟨-, hR, hV⟩ := W l0 (hmono _ hl0) hst
    exact ⟨hR'.trans hR.symm, fun x => (hV x).trans (hV' x).symm⟩
  · set s0 : Conf (Torus d n) × (Torus d n → ℕ) := (initK α κ.1.1, fun _ => 0) with hs0
    set s := holdT α (insert j S) κ with hs
    have hsr : s = runListK tstep α κ l0 := hR'
    have hB : ∀ l', LegalFrom tstep H κ s0 l' → l'.length ≤ l.length := fun l' h => by
      have hdom := (W l hl hls).1 l' ((legalW_iff_legalFrom tstep H κ α l').2 h)
      exact (List.subperm_ext_iff.2 fun x _ => hdom x).length_le
    have h0 : LevelRep tstep H κ s0 s [] l0 := by
      refine ⟨(legalW_iff_legalFrom tstep H κ α l0).1 (hmono _ hl0), ?_⟩
      rw [hsr]; rfl
    have hsst : ∀ x ≠ j, actives (s.1 x) ≤ keepsW H x := fun x hx => by
      rw [hsr, ← hkeep' x hx]; exact hl0s x (Set.mem_univ _)
    have inv := release_inv hB j s l0 h0 hsst
    have hrel : ∀ k, relT α S j κ k = levelW tstep κ H j s k := fun _ => rfl
    -- After more depths than a legal list is long nothing is pending.
    have hend : ∀ k, l.length + 1 ≤ k → ∀ L,
        LevelRep tstep H κ s0 (levelW tstep κ H j s k).1 (levelW tstep κ H j s k).2 (l0 ++ L) →
        ((levelW tstep κ H j s k).2 ≠ [] → k ≤ L.length) →
        (levelW tstep κ H j s k).2 = [] := by
      intro k hk L h1 h2
      by_contra hne
      have h3 := h2 hne
      have h4 := hB _ h1.1
      rw [List.length_append] at h4
      omega
    -- Then the pending-free state is the outcome with `S` held, and the list carries its visits.
    have hfin : ∀ k, l.length + 1 ≤ k → ∀ L,
        LevelRep tstep H κ s0 (levelW tstep κ H j s k).1 (levelW tstep κ H j s k).2 (l0 ++ L) →
        (levelW tstep κ H j s k).2 = [] →
        (∀ x, actives ((levelW tstep κ H j s k).1.1 x) ≤ keepsW H x) →
        runListK tstep α κ (l0 ++ L) = (levelW tstep κ H j s k).1 ∧
          LegalW tstep Set.univ H α κ (l0 ++ L) ∧ StableW tstep Set.univ H α κ (l0 ++ L) := by
      intro k _ L h1 h2 h3
      have hrun : runListK tstep α κ (l0 ++ L) = (levelW tstep κ H j s k).1 := by
        refine h1.2.trans ?_
        rw [h2]
        rfl
      refine ⟨hrun, (legalW_iff_legalFrom tstep H κ α _).2 h1.1, fun x _ => ?_⟩
      rw [hrun]; exact h3 x
    refine ⟨⟨l.length + 1, fun k hk => ?_⟩, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
    · obtain ⟨L, h1, hst, hlen, -⟩ := inv k
      have hnil := hend k hk L h1 hlen
      obtain ⟨hrun, hleg, hstab⟩ := hfin k hk L h1 hnil hst
      rw [hrel]
      exact ⟨hnil, hrun.symm.trans (W _ hleg hstab).2.1.symm⟩
    · by_cases hp' : ∃ i, x ∈ (relT α S j κ i).2
      · exact Or.inr hp'
      refine Or.inl ?_
      rcases eq_or_ne x j with rfl | hxj
      · exact hv
      obtain ⟨L, h1, hst, hlen, hfar⟩ := inv (l.length + 1)
      have hnil := hend _ le_rfl L h1 hlen
      obtain ⟨hrun, hleg, hstab⟩ := hfin _ le_rfl L h1 hnil hst
      obtain ⟨hxL, hxs⟩ := hfar x hxj (fun i hi => hp' ⟨i, hi⟩)
      obtain ⟨-, k, -, hpos⟩ := ((W _ hleg hstab).2.2 x).1 hx
      rcases le_or_gt k l0.length with hk | hk
      · rw [List.take_append_of_le_length hk] at hpos
        exact (hV' x).2 ⟨Set.mem_univ _, k, hk, hpos⟩
      refine (hV' x).2 ⟨Set.mem_univ _, l0.length, le_rfl, ?_⟩
      rw [List.take_length]
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk.le
      rw [List.take_length_add_append] at hpos
      have hle := actives_le_foldl_of_notMem tstep κ (L.drop m)
        (runListK tstep α κ (l0 ++ L.take m)) (x := x) (fun h => hxL (List.mem_of_mem_drop h))
      have hsplit : (L.drop m).foldl (toppleK tstep κ) (runListK tstep α κ (l0 ++ L.take m)) =
          runListK tstep α κ (l0 ++ L) := by
        rw [runListK, runListK, ← List.foldl_append, List.append_assoc, List.take_append_drop]
      rw [hsplit, hrun, hxs, hsr] at hle
      exact lt_of_lt_of_le hpos hle
    · rcases hx with hx | ⟨i, hi⟩
      · obtain ⟨-, l', hl', hpos⟩ := hx
        exact ⟨Set.mem_univ _, l', hmono _ hl', hpos⟩
      obtain ⟨L, h1, -, -, -⟩ := inv i
      refine ⟨Set.mem_univ _, l0 ++ L, (legalW_iff_legalFrom tstep H κ α _).2 h1.1, ?_⟩
      have h2 : (runListK tstep α κ (l0 ++ L)).1 x =
          arrive^[(levelW tstep κ H j s i).2.count x] ((levelW tstep κ H j s i).1.1 x) :=
        congrArg (fun q => q.1 x) h1.2
      rw [hrel] at hi
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_lt (List.count_pos_iff.2 hi)
      rw [h2, hc, Nat.zero_add, Function.iterate_succ_apply']
      generalize arrive^[c] ((levelW tstep κ H j s i).1.1 x) = o
      cases o <;> simp [arrive, actives]

end ArwHighDim.Seeded.Lower
