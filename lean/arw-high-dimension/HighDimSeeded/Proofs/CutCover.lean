/-
`pol:lem:couple`, the covering of a bad pair (l.156-160): it gives a coincidence across `h / 2`
generations of steps below one vertex.
-/
import HighDimSeeded.TailPieces
import HighDimSeeded.Proofs.Shared.Index

set_option autoImplicit false

namespace ArwHighDim.Seeded

open ArwMonotonicity

variable {d : ℕ}

open Index (iterate_parent_le gen_mono gen_parent_add_one alive_parent alive_parent_iterate)

private lemma gen_parent_iterate (m k : ℕ) (hm : m ≤ gen k) :
    gen (parent^[m] k) = gen k - m ∧ parent^[m] k + 1 = (k + 1) / 2 ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    obtain ⟨h1, h2⟩ := ih (by omega)
    have h0 : parent^[m] k ≠ 0 := by
      intro h
      have hg0 : gen 0 = 0 := by simp [gen, Nat.log2_def]
      rw [h, hg0] at h1
      omega
    rw [Function.iterate_succ_apply']
    refine ⟨?_, ?_⟩
    · have := gen_parent_add_one h0
      omega
    · have h3 : ∀ x : ℕ, x ≠ 0 → parent x + 1 = (x + 1) / 2 := by
        intro x hx
        unfold parent
        omega
      rw [h3 _ h0, h2, Nat.div_div_eq_div_mul, pow_succ]

/-- A vertex is the vertex number `(k + 1) % 2 ^ m` below its `m`-th ancestor. -/
private lemma descIx_parent_iterate (m k : ℕ) (hm : m ≤ gen k) :
    descIx (parent^[m] k) m ((k + 1) % 2 ^ m) = k := by
  unfold descIx
  rw [(gen_parent_iterate m k hm).2, Nat.mul_comm, Nat.div_add_mod]
  omega

open scoped Classical in
private lemma rankA_mono (seed : Bool) (h : ℕ∞) (ω : Marks d) {j v : ℕ} (hjv : j ≤ v) :
    rankA seed h ω j ≤ rankA seed h ω v := by
  unfold rankA
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.range_subset_range.2 hjv))

theorem CutCoverStmt_holds : CutCoverStmt := by
  rintro d seed h N ω h2 ⟨j, v, hjv, haj, hav, hr, hpos, hnb⟩
  -- the generation of `v` is above the lookback depth
  have hgv : h < gen v := by
    by_contra hle
    rw [not_lt] at hle
    apply hnb
    have htop : top (h : ℕ∞) v = parent^[gen v] v := by
      unfold top
      rw [min_eq_right (by exact_mod_cast hle), ENat.toNat_natCast]
    have h0 : parent^[gen v] v = 0 := by
      have h := (gen_parent_iterate (gen v) v le_rfl).2
      have h' : (v + 1) / 2 ^ gen v ≤ 1 := by
        have hlt : v + 1 < 2 ^ (gen v + 1) := by
          unfold gen
          exact Nat.lt_log2_self
        have : (v + 1) / 2 ^ gen v < 2 := by
          rw [Nat.div_lt_iff_lt_mul (by positivity)]
          rw [pow_succ'] at hlt
          exact hlt
        omega
      omega
    have hg0 : gen 0 = 0 := by simp [gen, Nat.log2_def]
    rw [htop, h0]
    refine ⟨by omega, ?_⟩
    rw [hg0, Nat.sub_zero]
    have h := (gen_parent_iterate (gen j) j le_rfl).1
    by_contra hne
    have h1 := gen_parent_add_one hne
    omega
  have htop : top (h : ℕ∞) v = parent^[h] v := by
    unfold top
    rw [min_eq_left (by exact_mod_cast hgv.le), ENat.toNat_natCast]
  have hm : h / 2 ≤ gen v := by omega
  set c := parent^[h / 2] v with hc
  have hgc : gen c = gen v - h / 2 := (gen_parent_iterate _ _ hm).1
  have hdesc : descIx c (h / 2) ((v + 1) % 2 ^ (h / 2)) = v := descIx_parent_iterate _ _ hm
  have hac : Alive seed h ω c := alive_parent_iterate seed h ω _ _ hav
  have hrc : rankA seed h ω c < N :=
    lt_of_le_of_lt (rankA_mono seed h ω (iterate_parent_le _ _)) hr
  have hrj : rankA seed h ω j < N := lt_of_le_of_lt (rankA_mono seed h ω hjv.le) hr
  refine ⟨c, hac, hrc, (v + 1) % 2 ^ (h / 2), Nat.mod_lt _ (by positivity), ?_⟩
  rw [hdesc]
  by_cases hcase : gen j ≤ gen c
  · exact Or.inl ⟨j, haj, hrj, hcase, hpos⟩
  rw [not_le] at hcase
  set m := gen j - gen c with hmdef
  have hmj : m ≤ gen j := by omega
  have hgjv : gen j ≤ gen v := gen_mono hjv.le
  have hmh : m ≤ h / 2 := by omega
  set c' := parent^[m] j with hc'
  have hgc' : gen c' = gen c := by
    have := (gen_parent_iterate m j hmj).1
    rw [← hc'] at this
    omega
  refine Or.inr ⟨c', ?_, hgc', alive_parent_iterate seed h ω _ _ haj,
    lt_of_le_of_lt (rankA_mono seed h ω (iterate_parent_le _ _)) hrj,
    m, hmh, (j + 1) % 2 ^ m, Nat.mod_lt _ (by positivity), ?_⟩
  · intro hcc
    apply hnb
    rw [htop]
    have hgt : gen (parent^[h] v) = gen v - h := (gen_parent_iterate _ _ hgv.le).1
    refine ⟨by omega, ?_⟩
    have hsplit : gen j - gen (parent^[h] v) = (h - h / 2) + m := by omega
    rw [hsplit, Function.iterate_add_apply, ← hc', hcc, hc, ← Function.iterate_add_apply,
      Nat.sub_add_cancel (by omega : h / 2 ≤ h)]
  · rw [hc', descIx_parent_iterate m j hmj]
    exact hpos

end ArwHighDim.Seeded
