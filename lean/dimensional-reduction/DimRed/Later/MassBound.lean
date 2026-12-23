module

public import DimRed.Later.PlanarWalk
public import DimRed.Later.BinomLower

@[expose] public section

/-! A nonnegative function with `u 0 = 0` and `Δu ≤ 1` has mass at most `C L⁴` in a square. -/

namespace DimRed.Later

open LatticeProb DimRed Finset

lemma walkStep_le {g h : Site 2 → ℝ} (hgh : ∀ x, g x ≤ h x) (x : Site 2) :
    walkStep g x ≤ walkStep h x := by
  unfold walkStep nbrSumR
  refine div_le_div_of_nonneg_right (sum_le_sum fun i _ => add_le_add (hgh _) (hgh _))
    (by norm_num)

lemma walkStep_add_const (g : Site 2 → ℝ) (c : ℝ) (x : Site 2) :
    walkStep (fun y => g y + c) x = walkStep g x + c := by
  simp only [walkStep, nbrSumR, Fin.sum_univ_two]
  ring

lemma walkStep_iterate_le (f : Site 2 → ℝ) (hf : ∀ x, walkStep f x ≤ f x + 1 / 4) (t : ℕ)
    (x : Site 2) : (walkStep^[t] f) x ≤ f x + t / 4 := by
  induction t generalizing x with
  | zero => simp
  | succ t ih =>
    rw [Function.iterate_succ_apply']
    refine (walkStep_le ih x).trans ?_
    rw [walkStep_add_const]
    push_cast
    linarith [hf x]

theorem massBound_holds : PlanarWalk → BinomLower → MassBound := by
  intro hW hB
  obtain ⟨c, hc, hB⟩ := hB
  refine ⟨40 / c ^ 2, fun u hu0 h00 hlap L hL => ?_⟩
  set f : Site 2 → ℝ := fun x => (u x : ℝ) with hf
  have hstep : ∀ x, walkStep f x ≤ f x + 1 / 4 := by
    intro x
    have h := hlap x
    have hn : nbrSum u x ≤ 4 * u x + 1 := by
      simp only [DimRed.lap] at h
      push_cast at h
      omega
    have hcast : nbrSumR f x = (nbrSum u x : ℝ) := by
      simp [nbrSumR, nbrSum, hf]
    have hnR : (nbrSum u x : ℝ) ≤ 4 * (u x : ℝ) + 1 := by exact_mod_cast hn
    simp only [walkStep, hf]
    simp only [hf] at hcast
    linarith
  have hLR : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hL0 : (0 : ℝ) < L := by linarith
  set box := Icc (fun _ : Fin 2 => -(L : ℤ)) (fun _ => (L : ℤ)) with hbox
  have hclass : ∀ p : ℕ, p ≤ 1 →
      ∑ x ∈ box.filter (fun x => (x 0 + x 1 + (p : ℤ)) % 2 = 0), (u x : ℝ)
        ≤ 65 / 4 * (L : ℝ) ^ 4 / c ^ 2 := by
    intro p hp
    set S := box.filter (fun x => (x 0 + x 1 + (p : ℤ)) % 2 = 0) with hS
    set t := 64 * L ^ 2 + p with ht
    have hLt : 2 * L ≤ t := by
      have : L ≤ L ^ 2 := Nat.le_self_pow (by norm_num) L
      omega
    set φ : Site 2 → ℕ × ℕ := fun x =>
      (((x 0 + x 1 + t) / 2).toNat, ((x 0 - x 1 + t) / 2).toNat) with hφ
    set w : ℕ × ℕ → ℝ := fun y => (t.choose y.1 : ℝ) * (t.choose y.2 : ℝ) / 4 ^ t with hw
    set g : ℕ × ℕ → ℝ := fun y => f ![(y.1 : ℤ) + y.2 - t, (y.1 : ℤ) - y.2] with hg
    have hφx : ∀ x ∈ S, 2 * ((φ x).1 : ℤ) = x 0 + x 1 + t ∧ 2 * ((φ x).2 : ℤ) = x 0 - x 1 + t
        ∧ |x 0 + x 1| ≤ 2 * (L : ℤ) ∧ |x 0 - x 1| ≤ 2 * (L : ℤ) := by
      intro x hx
      rw [hS, mem_filter, hbox, mem_Icc] at hx
      obtain ⟨⟨hlo, hhi⟩, hpar⟩ := hx
      have a0 : -(L : ℤ) ≤ x 0 := hlo 0
      have a1 : -(L : ℤ) ≤ x 1 := hlo 1
      have b0 : x 0 ≤ (L : ℤ) := hhi 0
      have b1 : x 1 ≤ (L : ℤ) := hhi 1
      have htp : (t : ℤ) % 2 = (p : ℤ) % 2 := by
        rw [ht]
        push_cast
        omega
      have htL : 2 * (L : ℤ) ≤ t := by exact_mod_cast hLt
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp only [hφ]
        omega
      · simp only [hφ]
        omega
      · rw [abs_le]
        omega
      · rw [abs_le]
        omega
    have hsite : ∀ x ∈ S, g (φ x) = f x := by
      intro x hx
      obtain ⟨h1, h2, -, -⟩ := hφx x hx
      simp only [hg]
      congr 1
      ext i
      fin_cases i <;> simp <;> omega
    have hweight : ∀ x ∈ S, (c / (L : ℝ)) ^ 2 ≤ w (φ x) := by
      intro x hx
      obtain ⟨h1, h2, h3, h4⟩ := hφx x hx
      have hc1 : c / (L : ℝ) ≤ (t.choose (φ x).1 : ℝ) / 2 ^ t := by
        refine hB L hL t (by omega) (by omega) _ ?_
        rw [h1]
        simpa using h3
      have hc2 : c / (L : ℝ) ≤ (t.choose (φ x).2 : ℝ) / 2 ^ t := by
        refine hB L hL t (by omega) (by omega) _ ?_
        rw [h2]
        simpa using h4
      have h0 : 0 ≤ c / (L : ℝ) := by positivity
      have h := mul_le_mul hc1 hc2 h0 (h0.trans hc1)
      have h4t : (4 : ℝ) ^ t = 2 ^ t * 2 ^ t := by
        rw [← mul_pow]
        norm_num
      rw [sq]
      refine h.trans_eq ?_
      simp only [hw]
      rw [h4t, div_mul_div_comm]
    have hinj : Set.InjOn φ S := by
      intro x hx y hy hxy
      obtain ⟨h1, h2, -, -⟩ := hφx x hx
      obtain ⟨h3, h4, -, -⟩ := hφx y hy
      rw [hxy] at h1 h2
      ext i
      fin_cases i
      · change x 0 = y 0
        omega
      · change x 1 = y 1
        omega
    have himg : S.image φ ⊆ range (t + 1) ×ˢ range (t + 1) := by
      intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      obtain ⟨h1, h2, h3, h4⟩ := hφx x hx
      rw [abs_le] at h3 h4
      have htL : 2 * (L : ℤ) ≤ t := by exact_mod_cast hLt
      simp only [mem_product, mem_range]
      omega
    have hg0 : ∀ y, 0 ≤ w y * g y := by
      intro y
      refine mul_nonneg (by simp only [hw]; positivity) ?_
      simp only [hg, hf]
      exact_mod_cast hu0 _
    have hmain : (c / (L : ℝ)) ^ 2 * ∑ x ∈ S, (u x : ℝ) ≤ t / 4 := by
      calc (c / (L : ℝ)) ^ 2 * ∑ x ∈ S, (u x : ℝ)
          ≤ ∑ x ∈ S, w (φ x) * g (φ x) := by
            rw [mul_sum]
            refine sum_le_sum fun x hx => ?_
            rw [hsite x hx]
            exact mul_le_mul_of_nonneg_right (hweight x hx) (show (0 : ℝ) ≤ (u x : ℝ) by exact_mod_cast hu0 x)
        _ = ∑ y ∈ S.image φ, w y * g y := (sum_image (f := fun y => w y * g y) hinj).symm
        _ ≤ ∑ y ∈ range (t + 1) ×ˢ range (t + 1), w y * g y :=
            sum_le_sum_of_subset_of_nonneg himg fun y _ _ => hg0 y
        _ = (walkStep^[t] f) 0 := by
            rw [sum_product, hW f t]
        _ ≤ t / 4 := by
            have := walkStep_iterate_le f hstep t 0
            have h0 : f 0 = 0 := by simp [hf, h00]
            linarith
    have htR : (t : ℝ) ≤ 65 * (L : ℝ) ^ 2 := by
      have hpR : (p : ℝ) ≤ 1 := by exact_mod_cast hp
      have hL2 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := one_le_pow₀ hLR
      rw [ht]
      push_cast
      linarith
    rw [le_div_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_right hmain (sq_nonneg (L : ℝ))
    have e1 : (c / (L : ℝ)) ^ 2 * (∑ x ∈ S, (u x : ℝ)) * (L : ℝ) ^ 2
        = (∑ x ∈ S, (u x : ℝ)) * c ^ 2 := by
      field_simp
    rw [e1] at h
    have h2 := mul_le_mul_of_nonneg_right htR (sq_nonneg (L : ℝ))
    nlinarith
  have h0 := hclass 0 (by norm_num)
  have h1 := hclass 1 le_rfl
  have hsplit : box.filter (fun x => ¬ (x 0 + x 1 + ((0 : ℕ) : ℤ)) % 2 = 0)
      = box.filter (fun x => (x 0 + x 1 + ((1 : ℕ) : ℤ)) % 2 = 0) := by
    refine filter_congr fun x _ => ?_
    push_cast
    omega
  have hall := sum_filter_add_sum_filter_not box
    (fun x => (x 0 + x 1 + ((0 : ℕ) : ℤ)) % 2 = 0) (fun x => (u x : ℝ))
  rw [hsplit] at hall
  push_cast
  push_cast at h0 h1 hall
  rw [← hall]
  have hc2 : (0 : ℝ) < c ^ 2 := by positivity
  have hfin : 65 / 4 * (L : ℝ) ^ 4 / c ^ 2 + 65 / 4 * (L : ℝ) ^ 4 / c ^ 2
      ≤ 40 / c ^ 2 * (L : ℝ) ^ 4 := by
    have e1 : 65 / 4 * (L : ℝ) ^ 4 / c ^ 2 + 65 / 4 * (L : ℝ) ^ 4 / c ^ 2
        = (65 / 2 * (L : ℝ) ^ 4) / c ^ 2 := by ring
    have e2 : 40 / c ^ 2 * (L : ℝ) ^ 4 = (40 * (L : ℝ) ^ 4) / c ^ 2 := by ring
    rw [e1, e2]
    refine div_le_div_of_nonneg_right ?_ hc2.le
    have : (0 : ℝ) ≤ (L : ℝ) ^ 4 := by positivity
    linarith
  linarith

theorem massBound_closed : MassBound := massBound_holds planarWalk_holds binomLower_holds

end DimRed.Later
