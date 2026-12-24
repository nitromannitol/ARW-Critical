/-
A site has at most `(H + 1) 2^(H+1)` accepted vertices. Their addresses are distinct, they lie in
the tree of the first one, the forest is binary, and such an address is fixed by its depth and its
last `H` entries.
-/
import HighDimSeeded.Lower.Proofs.Shared.ExploInv

set_option autoImplicit false

open MeasureTheory ArwMonotonicity ArwDensity ArwThreshold

namespace ArwHighDim.Seeded.Lower.LowerCut

variable {d n : ℕ}

/-- The forest is binary. -/
private lemma binary (deliver : ExploDeliverStmt) (ghost : ExploGhostStmt)
    (κ : KEnvV (Torus d n) d) (hj : ExploJumps κ) (H : ℕ) (α : Torus d n →₀ ℕ) (k : ℕ) :
    ∀ u ∈ exploAddr (exploRun κ H α k), ∀ i ∈ u.2, i < 2 := by
  induction k with
  | zero => simp [exploRun, exploAddr, Exp.start]
  | succ k ih =>
    have hst := (ghost d n H κ hj α k).1
    rw [exploRun_succ]
    set E := exploRun κ H α k with hE
    have two : ∀ y, (exploT κ E y).2.length ≤ 2 := fun y =>
      (deliver d n κ hj E.conf E.cnt y hst).2.2.2.1
    have hacc : ∀ u ∈ E.acc.map Prod.snd, ∀ i ∈ u.2, i < 2 := fun u hu =>
      ih u (List.mem_append_left _ hu)
    have hqueue : E.forest = true → ∀ q ∈ E.queue, ∀ i ∈ q.2.2, i < 2 := by
      intro hf q hq
      refine ih q.2 (List.mem_append_right _ ?_)
      rw [ite_eq_left hf]
      exact List.mem_map_of_mem hq
    refine explo_step_cases κ H E (fun E' => ∀ u ∈ exploAddr E', ∀ i ∈ u.2, i < 2)
      ?_ ?_ ?_ ?_ (fun _ _ _ => ih) ?_
    · intro y w rest hq hf _ u hu i hi
      have hw : ∀ j ∈ w.2, j < 2 :=
        hqueue hf (y, w) (by rw [hq]; exact List.mem_cons_self)
      simp only [exploAddr, hf, ite_true, List.map_append, List.mem_append] at hu
      rcases hu with (hu | hu) | (hu | hu)
      · exact hacc u hu i hi
      · simp only [List.map_cons, List.map_nil, List.mem_singleton] at hu
        exact hw i (hu ▸ hi)
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hu
        exact hqueue hf q (by rw [hq]; exact List.mem_cons_of_mem _ hqm) i hi
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, hj', rfl⟩ := List.mem_mapIdx.1 hqm
        rcases List.mem_append.1 hi with hi | hi
        · exact hw i hi
        · rw [List.mem_singleton] at hi
          have := two y
          omega
    · intro y w rest hq hf _ u hu i hi
      refine ih u ?_ i hi
      simp only [exploAddr, hf, ite_true, List.mem_append] at hu ⊢
      rcases hu with hu | hu
      · exact Or.inl hu
      · rw [hq]
        exact Or.inr (List.mem_cons_of_mem _ hu)
    · intro y w rest _ hf u hu
      simp only [exploAddr, hf, Bool.false_eq_true, ite_false, List.append_nil] at hu
      exact hacc u hu
    · intro _ _ u hu
      simp only [exploAddr, Bool.false_eq_true, ite_false, List.append_nil] at hu
      exact hacc u hu
    · intro _ _ _ u hu i hi
      simp only [exploAddr, ite_true, List.mem_append] at hu
      rcases hu with hu | hu
      · exact hacc u hu i hi
      · obtain ⟨q, hqm, rfl⟩ := List.mem_map.1 hu
        obtain ⟨j, _, rfl⟩ := List.mem_mapIdx.1 hqm
        exact absurd hi List.not_mem_nil

/-- The binary words of length `l`. -/
private def words : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | l + 1 => (words l).image (List.cons 0) ∪ (words l).image (List.cons 1)

private lemma mem_words (s : List ℕ) (h : ∀ i ∈ s, i < 2) : s ∈ words s.length := by
  induction s with
  | nil => exact Finset.mem_singleton_self _
  | cons a s ih =>
    have hs := ih fun i hi => h i (List.mem_cons_of_mem _ hi)
    have ha : a = 0 ∨ a = 1 := by
      have := h a List.mem_cons_self
      omega
    rw [List.length_cons, words, Finset.mem_union, Finset.mem_image, Finset.mem_image]
    rcases ha with rfl | rfl
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

private lemma card_words (l : ℕ) : (words l).card ≤ 2 ^ l := by
  induction l with
  | zero => exact le_rfl
  | succ l ih =>
    refine (Finset.card_union_le _ _).trans ?_
    have h0 := Finset.card_image_le (s := words l) (f := List.cons 0)
    have h1 := Finset.card_image_le (s := words l) (f := List.cons 1)
    rw [pow_succ]
    omega

theorem ExploCountPiece_holds : ExploCountPiece := by
  classical
  intro deliver ghost _ H
  refine ⟨(H + 1) * 2 ^ (H + 1), fun d n κ hj α k x => ?_⟩
  have I := exploInv_run κ H α k
  have hbin := binary deliver ghost κ hj H α k
  set E := exploRun κ H α k with hE
  set L := E.acc.filter fun q => decide (q.1 = x) with hL
  have hsub : L.Sublist E.acc := List.filter_sublist
  have hnd : (L.map Prod.snd).Nodup :=
    I.addr_nodup.sublist ((hsub.map Prod.snd).trans (List.sublist_append_left _ _))
  cases hLc : L with
  | nil => exact Nat.zero_le _
  | cons q₀ t =>
    rw [← hLc]
    set v := q₀.2 with hv
    have hrel : ∀ q ∈ L, q = q₀ ∨
        (v.2.length ≤ q.2.2.length ∧ q.2.1 = v.1 ∧
          q.2.2.take (q.2.2.length - H) <+: v.2) := by
      intro q hq
      rw [hLc, List.mem_cons] at hq
      rcases hq with h | h
      · exact Or.inl h
      · have h1 := I.acc_len.sublist hsub
        have h2 := I.acc_rule.sublist hsub
        rw [hLc, List.pairwise_cons] at h1 h2
        have hx : ∀ p ∈ L, p.1 = x := fun p hp => of_decide_eq_true (List.mem_filter.1 hp).2
        have hsite : q₀.1 = q.1 := by
          rw [hx q₀ (by rw [hLc]; exact List.mem_cons_self),
            hx q (by rw [hLc]; exact List.mem_cons_of_mem _ h)]
        have hr := h2.1 q h hsite
        exact Or.inr ⟨h1.1 q h hr.1, hr.1.symm, hr.2⟩
    have hall : ∀ q ∈ L, v.2.length ≤ q.2.2.length ∧ q.2.2.length ≤ v.2.length + H ∧
        q.2.1 = v.1 ∧ q.2.2.take (q.2.2.length - H) <+: v.2 := by
      intro q hq
      rcases hrel q hq with rfl | ⟨h1, h2, h3⟩
      · exact ⟨le_rfl, Nat.le_add_right _ _, rfl, List.take_prefix _ _⟩
      · have h4 := h3.length_le
        rw [List.length_take] at h4
        exact ⟨h1, by omega, h2, h3⟩
    set code : Vtx → ℕ × List ℕ := fun u => (u.2.length, u.2.drop (u.2.length - H)) with hcode
    set T : Finset (ℕ × List ℕ) := (Finset.Icc v.2.length (v.2.length + H)).biUnion fun m =>
      (words (min m H)).image fun s => (m, s) with hT
    have hmaps : ∀ u ∈ (L.map Prod.snd).toFinset, code u ∈ T := by
      intro u hu
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hu)
      obtain ⟨h1, h2, -, -⟩ := hall q hq
      have hlen : (q.2.2.drop (q.2.2.length - H)).length = min q.2.2.length H := by
        rw [List.length_drop]
        omega
      have hb : ∀ i ∈ q.2.2.drop (q.2.2.length - H), i < 2 := fun i hi =>
        hbin q.2 (List.mem_append_left _ (List.mem_map_of_mem (hsub.subset hq))) i
          (List.mem_of_mem_drop hi)
      refine Finset.mem_biUnion.2 ⟨q.2.2.length, Finset.mem_Icc.2 ⟨h1, h2⟩,
        Finset.mem_image.2 ⟨_, ?_, rfl⟩⟩
      rw [← hlen]
      exact mem_words _ hb
    have hinj : Set.InjOn code ↑(L.map Prod.snd).toFinset := by
      intro a ha b hb e
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 ha)
      obtain ⟨q, hq, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hb)
      obtain ⟨-, -, hr1, hp1⟩ := hall p hp
      obtain ⟨-, -, hr2, hq1⟩ := hall q hq
      simp only [hcode, Prod.mk.injEq] at e
      obtain ⟨elen, edrop⟩ := e
      refine Prod.ext (hr1.trans hr2.symm) ?_
      have htake : p.2.2.take (p.2.2.length - H) = q.2.2.take (q.2.2.length - H) := by
        have h1 := List.prefix_iff_eq_take.1 hp1
        have h2 := List.prefix_iff_eq_take.1 hq1
        rw [h1, h2, List.length_take, List.length_take, elen]
      rw [← List.take_append_drop (p.2.2.length - H) p.2.2,
        ← List.take_append_drop (q.2.2.length - H) q.2.2, htake, edrop]
    have hcard := Finset.card_le_card_of_injOn code hmaps hinj
    rw [List.toFinset_card_of_nodup hnd, List.length_map] at hcard
    refine hcard.trans ?_
    have hfib : ∀ m ∈ Finset.Icc v.2.length (v.2.length + H),
        ((words (min m H)).image fun s => (m, s)).card ≤ 2 ^ (H + 1) := fun m _ =>
      Finset.card_image_le.trans ((card_words _).trans
        (Nat.pow_le_pow_right two_pos (by omega)))
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_card_nsmul _ _ _ hfib).trans ?_)
    rw [Nat.card_Icc, smul_eq_mul]
    exact Nat.mul_le_mul_right _ (by omega)

end ArwHighDim.Seeded.Lower.LowerCut
