/-
A disjoint chain of cubes inside a cover of a nearest neighbour path: choose disjoint cubes
greedily, largest radius first, so that the tripled cubes cover the path, take a simple path in the
graph of the tripled cubes, and add up the steps.
-/
import ArwPoint.PiecesB

open MeasureTheory Filter ProbabilityTheory ArwMonotonicity ArwDensity ArwStacks
open scoped Topology NNReal ENNReal Classical

namespace ArwPoint

variable {d : ℕ}

private lemma mem_cube_iff (x z : Site d) (L : ℕ) : x ∈ nbox z L ↔ ∀ i, |x i - z i| ≤ (L : ℤ) := by
  simp only [nbox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]
  exact forall_congr' fun i => by omega

/-- A finite family of cubes has a disjoint subfamily such that every cube of the family meets a
member of the subfamily whose radius is at least its own. -/
lemma exists_disjoint_cubes (F : Finset (Site d × ℕ)) :
    ∃ G ⊆ F, (∀ q ∈ G, ∀ q' ∈ G, q ≠ q' → Disjoint (nbox q.1 q.2) (nbox q'.1 q'.2)) ∧
      ∀ q ∈ F, ∃ g ∈ G, q.2 ≤ g.2 ∧ ¬ Disjoint (nbox q.1 q.2) (nbox g.1 g.2) := by
  induction F using Finset.strongInduction with
  | _ F ih =>
    rcases F.eq_empty_or_nonempty with rfl | hne
    · exact ⟨∅, Finset.Subset.refl _, by simp, by simp⟩
    obtain ⟨m, hm, hmax⟩ := F.exists_max_image Prod.snd hne
    have hself : ¬ Disjoint (nbox m.1 m.2) (nbox m.1 m.2) := by
      rw [disjoint_self, Finset.bot_eq_empty, ← ne_eq, ← Finset.nonempty_iff_ne_empty]
      exact ⟨m.1, (mem_cube_iff _ _ _).2 fun i => by simp⟩
    set F' := F.filter fun q => Disjoint (nbox q.1 q.2) (nbox m.1 m.2) with hF'
    have hss : F' ⊂ F :=
      Finset.filter_ssubset.2 ⟨m, hm, hself⟩
    obtain ⟨G, hG, hdis, hcov⟩ := ih F' hss
    have hGm : ∀ g ∈ G, Disjoint (nbox g.1 g.2) (nbox m.1 m.2) := fun g hg =>
      (Finset.mem_filter.1 (hG hg)).2
    refine ⟨insert m G, Finset.insert_subset hm (hG.trans hss.subset), ?_, ?_⟩
    · intro q hq q' hq' hne'
      rcases Finset.mem_insert.1 hq with h | h <;> rcases Finset.mem_insert.1 hq' with h' | h'
      · exact absurd (h.trans h'.symm) hne'
      · exact h ▸ (hGm q' h').symm
      · exact h' ▸ hGm q h
      · exact hdis q h q' h' hne'
    · intro q hq
      by_cases h : Disjoint (nbox q.1 q.2) (nbox m.1 m.2)
      · obtain ⟨g, hg, h1, h2⟩ := hcov q (Finset.mem_filter.2 ⟨hq, h⟩)
        exact ⟨g, Finset.mem_insert_of_mem hg, h1, h2⟩
      · exact ⟨m, Finset.mem_insert_self _ _, hmax q hq, h⟩

/-- The steps of a chain of cubes add up to at most seven times the sum of the radii. -/
private lemma chain_length (i : Fin d) (t : List (Site d × ℕ)) :
    ∀ a : Site d × ℕ, (∀ q ∈ a :: t, 1 ≤ q.2) →
      (a :: t).IsChain (fun q q' => supNorm (q.1 - q'.1) ≤ 3 * q.2 + 3 * q'.2 + 1) →
      |((a :: t).getLast (List.cons_ne_nil _ _)).1 i - a.1 i| + 3 * (a.2 : ℤ)
          + 3 * (((a :: t).getLast (List.cons_ne_nil _ _)).2 : ℤ)
        ≤ 7 * ((((a :: t).map Prod.snd).sum : ℕ) : ℤ) := by
  induction t with
  | nil =>
    intro a _ _
    simp only [List.getLast_singleton, sub_self, abs_zero, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    omega
  | cons b t ih =>
    intro a h1 hc
    rw [List.isChain_cons_cons] at hc
    have hb := ih b (fun q hq => h1 q (List.mem_cons_of_mem _ hq)) hc.2
    have ha := h1 a List.mem_cons_self
    have hs : (a.1 i - b.1 i).natAbs ≤ 3 * a.2 + 3 * b.2 + 1 :=
      (Finset.le_sup (f := fun k => ((a.1 - b.1) k).natAbs) (Finset.mem_univ i)).trans hc.1
    rw [List.getLast_cons_cons, List.map_cons, List.sum_cons]
    set z := (b :: t).getLast (List.cons_ne_nil _ _) with hz
    have htri := abs_sub_le (z.1 i) (b.1 i) (a.1 i)
    have hs' : |b.1 i - a.1 i| ≤ 3 * (a.2 : ℤ) + 3 * (b.2 : ℤ) + 1 := by
      rw [abs_sub_comm, Int.abs_eq_natAbs]
      exact_mod_cast hs
    push_cast at hb ⊢
    omega

theorem VitaliChain_holds : VitaliChain := by
  intro d _ Γ x0 xe l _ hΓ hhead hlast ⟨i, hi⟩ F hcov hrad
  obtain ⟨G, hGF, hdis, hmeet⟩ := exists_disjoint_cubes F
  have hcov' : ∀ x ∈ Γ, ∃ g ∈ G, x ∈ nbox g.1 (3 * g.2) := by
    intro x hx
    obtain ⟨q, hq, hxq⟩ := hcov x hx
    obtain ⟨g, hg, hle, hnd⟩ := hmeet q hq
    obtain ⟨y, hyq, hyg⟩ := Finset.not_disjoint_iff.1 hnd
    refine ⟨g, hg, (mem_cube_iff _ _ _).2 fun j => ?_⟩
    have h1 := abs_le.1 ((mem_cube_iff _ _ _).1 hxq j)
    have h2 := abs_le.1 ((mem_cube_iff _ _ _).1 hyq j)
    have h3 := abs_le.1 ((mem_cube_iff _ _ _).1 hyg j)
    rw [abs_le]
    omega
  set Gr : SimpleGraph (Site d × ℕ) := SimpleGraph.fromRel fun a b =>
    a ∈ G ∧ b ∈ G ∧ supNorm (a.1 - b.1) ≤ 3 * a.2 + 3 * b.2 + 1 with hGr
  have hsymm : ∀ a b : Site d × ℕ, supNorm (a.1 - b.1) = supNorm (b.1 - a.1) := fun a b => by
    refine Finset.sup_congr rfl fun k _ => ?_
    simp only [Pi.sub_apply]
    omega
  have hadj : ∀ a b, Gr.Adj a b →
      a ∈ G ∧ b ∈ G ∧ supNorm (a.1 - b.1) ≤ 3 * a.2 + 3 * b.2 + 1 := by
    intro a b h
    rcases ((SimpleGraph.fromRel_adj _ _ _).1 h).2 with h' | ⟨hb, ha, h'⟩
    · exact h'
    · refine ⟨ha, hb, ?_⟩
      rw [hsymm]
      omega
  have hwalk : ∀ (L : List (Site d)) (x : Site d), (x :: L).IsChain Adj → (∀ y ∈ x :: L, y ∈ Γ) →
      ∀ g ∈ G, x ∈ nbox g.1 (3 * g.2) → ∀ g' ∈ G,
        (x :: L).getLast (List.cons_ne_nil _ _) ∈ nbox g'.1 (3 * g'.2) → Gr.Reachable g g' := by
    have hstep : ∀ (x y : Site d) (g g' : Site d × ℕ), g ∈ G → g' ∈ G → x ∈ nbox g.1 (3 * g.2) →
        y ∈ nbox g'.1 (3 * g'.2) → (∀ k, (x k - y k).natAbs ≤ 1) → Gr.Reachable g g' := by
      intro x y g g' hg hg' hx hy hxy
      by_cases he : g = g'
      · rw [he]
      refine SimpleGraph.Adj.reachable ((SimpleGraph.fromRel_adj _ _ _).2
        ⟨he, Or.inl ⟨hg, hg', Finset.sup_le fun k _ => ?_⟩⟩)
      have h1 := abs_le.1 ((mem_cube_iff _ _ _).1 hx k)
      have h2 := abs_le.1 ((mem_cube_iff _ _ _).1 hy k)
      have h3 := hxy k
      simp only [Pi.sub_apply]
      omega
    intro L
    induction L with
    | nil =>
      intro x _ _ g hg hx g' hg' hx'
      exact hstep x x g g' hg hg' hx hx' fun k => by simp
    | cons y L ih =>
      intro x hc hmem g hg hx g' hg' hz
      rw [List.isChain_cons_cons] at hc
      obtain ⟨h, hh, hyh⟩ := hcov' y (hmem y (by simp))
      refine (hstep x y g h hg hh hx hyh fun k => ?_).trans
        (ih y hc.2 (fun w hw => hmem w (List.mem_cons_of_mem _ hw)) h hh hyh g' hg'
          (by rwa [List.getLast_cons_cons] at hz))
      exact (Finset.single_le_sum (f := fun k => (x k - y k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)).trans hc.1.le
  obtain ⟨L, rfl⟩ : ∃ L, Γ = x0 :: L := by
    cases Γ with
    | nil => simp at hhead
    | cons a L => exact ⟨L, by rw [Option.some.inj hhead]⟩
  have hxe : (x0 :: L).getLast (List.cons_ne_nil _ _) = xe := by
    rw [List.getLast?_eq_some_getLast (List.cons_ne_nil _ _)] at hlast
    exact Option.some.inj hlast
  obtain ⟨g, hg, hx0g⟩ := hcov' x0 List.mem_cons_self
  obtain ⟨g', hg', hxeg⟩ := hcov' xe (hxe ▸ List.getLast_mem _)
  obtain ⟨p, hp⟩ := (hwalk L x0 hΓ (fun _ h => h) g hg hx0g g' hg' (hxe ▸ hxeg)).exists_isPath
  have hsupp : p.support = g :: p.support.tail := p.cons_tail_support.symm
  have hmemG : ∀ q ∈ p.support, q ∈ G := by
    have key : ∀ (a b : Site d × ℕ) (w : Gr.Walk a b), a ∈ G → ∀ q ∈ w.support, q ∈ G := by
      intro a b w
      induction w with
      | nil => intro ha q hq; simp at hq; exact hq ▸ ha
      | cons h w ih =>
        intro ha q hq
        rcases List.mem_cons.1 (by simpa using hq) with rfl | hq
        · exact ha
        · exact ih (hadj _ _ h).2.1 q hq
    exact key g g' p hg
  have hchain : p.support.IsChain
      (fun q q' => supNorm (q.1 - q'.1) ≤ 3 * q.2 + 3 * q'.2 + 1) :=
    p.isChain_adj_support.imp fun a b h => (hadj a b h).2.2
  refine ⟨p.support, p.support_ne_nil, fun q hq => hGF (hmemG q hq), ?_, ?_, hchain, ?_⟩
  · exact hp.support_nodup.pairwise_of_forall_ne fun a ha b hb hab =>
      hdis a (hmemG a ha) b (hmemG b hb) hab
  · intro q hq
    rw [hsupp] at hq
    exact Option.some.inj hq ▸ hx0g
  · have hz : p.support.getLast p.support_ne_nil = g' := p.getLast_support
    have h := chain_length i p.support.tail g
      (fun q hq => hrad q (hGF (hmemG q (hsupp ▸ hq)))) (hsupp ▸ hchain)
    have e : (g :: p.support.tail).getLast (List.cons_ne_nil _ _) = g' :=
      (List.getLast_congr _ _ hsupp.symm).trans hz
    rw [e, ← hsupp] at h
    have h1 := abs_le.1 ((mem_cube_iff _ _ _).1 hx0g i)
    have h2 := abs_le.1 ((mem_cube_iff _ _ _).1 hxeg i)
    have h3 : |xe i - x0 i| ≤ |g'.1 i - g.1 i| + 3 * (g.2 : ℤ) + 3 * (g'.2 : ℤ) := by
      have h4 := le_abs_self (g'.1 i - g.1 i)
      have h5 := neg_abs_le (g'.1 i - g.1 i)
      push_cast at h1 h2
      rw [abs_le]
      omega
    have h6 := hi.trans (h3.trans h)
    exact_mod_cast h6

end ArwPoint
