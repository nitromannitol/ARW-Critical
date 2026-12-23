import FinalRotors.K2
import FinalRotors.K2Loss

/-!
# The cancellations on a group where the retained references vary

`K2Group.core` is the estimate at one vertex, with the currents, the weights and the references as abstract
functions. `k2_group_holds` puts in the constants of the earlier statements.
-/

namespace FinalRotors

open LaplacianGrowth hiding Z2
open LaplacianGrowth.Stack AlignedRotor AlignedRotor.Circuit Complex
open scoped ENNReal

namespace K2Group

/-! ### Four directions -/

private lemma fin4 : ∀ d : Fin 4, d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by decide

private lemma pair_cases : ∀ g : Finset (Fin 4), g.card = 2 →
    (∃ d, g = {d, d + 1}) ∨ ∃ d, g = {d, d + 2} := by decide

private lemma ne_succ : ∀ d : Fin 4, d ≠ d + 1 := by decide

private lemma ne_opp : ∀ d : Fin 4, d ≠ d + 2 := by decide

private lemma off_pair : ∀ d : Fin 4, d + 1 ∉ ({d, d + 2} : Finset (Fin 4)) ∧
    d + 3 ∉ ({d, d + 2} : Finset (Fin 4)) := by decide

private lemma cross : ∀ (d : Fin 4) (g : Finset (Fin 4)), g.card = 2 → Disjoint g {d, d + 2} →
    d + 1 ∈ g ∨ d + 3 ∈ g → g = {d + 1, d + 3} := by decide

private lemma straight : ∀ d : Fin 4,
    (({d, d + 2} : Finset (Fin 4)) = {0, 2} ∧ ({d + 1, d + 3} : Finset (Fin 4)) = {1, 3}) ∨
    (({d, d + 2} : Finset (Fin 4)) = {1, 3} ∧ ({d + 1, d + 3} : Finset (Fin 4)) = {0, 2}) := by decide

private lemma sum_split (f : Fin 4 → ℝ) (d : Fin 4) :
    ∑ x, f x = (f d + f (d + 2)) + (f (d + 1) + f (d + 3)) := by
  have h : ∀ d : Fin 4, d = 0 ∧ d + 1 = 1 ∧ d + 2 = 2 ∧ d + 3 = 3 ∨
      d = 1 ∧ d + 1 = 2 ∧ d + 2 = 3 ∧ d + 3 = 0 ∨ d = 2 ∧ d + 1 = 3 ∧ d + 2 = 0 ∧ d + 3 = 1 ∨
      d = 3 ∧ d + 1 = 0 ∧ d + 2 = 1 ∧ d + 3 = 2 := by decide
  rw [Fin.sum_univ_four]
  rcases h d with ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ | ⟨h0, h1, h2, h3⟩ <;>
    rw [h1, h2, h3, h0] <;> ring

/-! ### A dominated sum -/

private lemma dom {α : Type*} {h F : α → ℝ} (hF : Summable F) (hb : ∀ a, |h a| ≤ F a) {M : ℝ}
    (hM : ∑' a, F a ≤ M) : Summable h ∧ |∑' a, h a| ≤ M := by
  have hs : Summable h := Summable.of_norm_bounded hF (fun a => by simpa using hb a)
  refine ⟨hs, ?_⟩
  have h1 : |∑' a, h a| ≤ ∑' a, |h a| := by
    simpa [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
  exact h1.trans ((hs.abs.tsum_le_tsum hb hF).trans hM)

/-! ### The estimate at one vertex -/

private lemma core (n : ℕ) (kc : Z2) (e : Z2 → Fin 4 → ℝ) (XE cor rt Et Zt : Fin 4 → ℝ)
    (G : Finset (Finset (Fin 4))) (Ret : Ref → Prop) (V : Z2 → ℝ) (w : Ref → ℝ) (r p : Ref → Fin 4 → ℝ)
    (σ2 β err Cw M1 M2 M3 M4 : ℝ) (hσ : 0 ≤ σ2) (hβ : 0 ≤ β) (herr : 0 ≤ err) (hCw : 0 ≤ Cw)
    (hM1 : 0 ≤ M1) (hM2 : 0 ≤ M2) (hM3 : 0 ≤ M3) (hM4 : 0 ≤ M4)
    (hG : IsGroups n kc e (fun d => XE d - cor d) G)
    (hRet : ∀ a, Ret a → InBall n kc a.1.1) (hV : ∀ k, 0 ≤ V k)
    (hw0 : ∀ a, 0 ≤ w a) (hwV : ∀ a : Ref, w a ≤ Cw * V a.1.1) (hws : HasSum w 1)
    (hr : ∀ a d, r a d = p a d - e a.1.1 d / 2) (hp : ∀ a d, |p a d| ≤ 1)
    (hdisc : ∀ d,
      Summable (Set.indicator {a | ¬ Ret a} (fun a : Ref => V a.1.1 * (1 + |e a.1.1 d - e kc d|))) ∧
      ∑' a, Set.indicator {a | ¬ Ret a} (fun a : Ref => V a.1.1 * (1 + |e a.1.1 d - e kc d|)) a ≤ M2 * β)
    (hnear : ∀ a, Ret a → ∀ d, |rt d - r a d| ≤ M1)
    (hpair : ∀ g ∈ G, (∃ c c' : Ref, Ret c ∧ Ret c' ∧ ∃ d ∈ g, e c.1.1 d ≠ e c'.1.1 d) →
      ∀ a b : Ref, Ret a → Ret b → ∀ d ∈ g, ∀ d' ∈ g,
        r a d - r a d' = r b d - r b d' ∧ rt d - r a d + cor d / 2 = rt d' - r a d' + cor d' / 2)
    (hcor : ∀ d, |cor d| ≤ err) (hEt : ∑ d, Et d = 0) (he0 : ∀ k, ∑ d, e k d = 0)
    (hout : ∀ d, (∀ g ∈ G, (∃ c c' : Ref, Ret c ∧ Ret c' ∧ ∃ d ∈ g, e c.1.1 d ≠ e c'.1.1 d) → d ∉ g) →
      |Et d - ∑' a, w a * e a.1.1 d| ≤ M3 * (σ2 * β + err))
    (htr2 : ∀ (z0 : ℝ) d,
      |(Et d - ∑' a, w a * e a.1.1 d) + (Et (d + 1) - ∑' a, w a * e a.1.1 (d + 1))|
        ≤ M4 * (σ2 * (∑' k, V k * |e k d + e k (d + 1) - z0|) + err))
    (htr4 : ∀ (z0 : ℝ) d d',
      |(Zt d - ∑' a, w a * r a d) - (Zt d' - ∑' a, w a * r a d')|
        ≤ M4 * (σ2 * (∑' a : Ref, V a.1.1 * |r a d - r a d' - z0|) + err))
    (g : Finset (Fin 4)) (hg : g ∈ G)
    (hvar : ∃ c c' : Ref, Ret c ∧ Ret c' ∧ ∃ d ∈ g, e c.1.1 d ≠ e c'.1.1 d) (K : ℝ)
    (hK : K = 10 + 2 * Cw * M2 + M4 * (2 * M2 + 1) + 2 * M3 + M4 * (6 * M2 + 1) + 2 * Cw * (M1 + 3) * M2) :
    |∑ d ∈ g, (XE d - ∑' a, w a * e a.1.1 d)| ≤ K * (β + err) ∧
    |∑ d ∈ g, (Et d - ∑' a, w a * e a.1.1 d)| ≤ K * (σ2 * β + err) ∧
    ∀ d ∈ g, ∀ d' ∈ g,
      |(Zt d - ∑' a, w a * r a d) - (Zt d' - ∑' a, w a * r a d')| ≤ K * (σ2 * β + err) ∧
      |(rt d - ∑' a, w a * r a d) - (rt d' - ∑' a, w a * r a d')| ≤ K * (β + err) := by
  have p1 : 0 ≤ 2 * Cw * M2 := by positivity
  have p2 : 0 ≤ M4 * (2 * M2 + 1) := by positivity
  have p3 : 0 ≤ 2 * M3 := by positivity
  have p4 : 0 ≤ M4 * (6 * M2 + 1) := by positivity
  have p5 : 0 ≤ 2 * Cw * (M1 + 3) * M2 := by positivity
  have fin : ∀ a b y : ℝ, a ≤ K → b ≤ K → 0 ≤ y → a * y + b * err ≤ K * (y + err) := by
    intro a b y ha hb hy
    nlinarith [mul_le_mul_of_nonneg_right ha hy, mul_le_mul_of_nonneg_right hb herr]
  set F : Fin 4 → Ref → ℝ := fun d =>
    Set.indicator {a | ¬ Ret a} (fun a : Ref => V a.1.1 * (1 + |e a.1.1 d - e kc d|)) with hF
  have F0 : ∀ d a, 0 ≤ F d a := fun d a =>
    Set.indicator_nonneg (fun a _ => mul_nonneg (hV _) (by positivity)) a
  have Fn : ∀ d a, ¬ Ret a → F d a = V a.1.1 * (1 + |e a.1.1 d - e kc d|) := fun d a h =>
    Set.indicator_of_mem (show a ∈ {a | ¬ Ret a} from h) _
  have kcB : InBall n kc kc := by simp [InBall]
  obtain ⟨hcard, hdisj, hstr, hsame, hgr⟩ := hG
  have one : ∀ k, InBall n kc k → ∀ d, |e k d - e kc d| ≤ 1 := by
    intro k hk d
    by_cases h : ∃ g ∈ G, d ∈ g
    · obtain ⟨g', hg', hd⟩ := h
      obtain ⟨r0, C, hC, -, hval, -, -, -⟩ := hgr g' hg'
      have hCd : |C d| = 1 := by rcases hC d hd with h | h <;> simp [h]
      rcases hval k hk with h1 | h1 <;> rcases hval kc kcB with h2 | h2 <;>
        rw [h1 d hd, h2 d hd] <;> simp [hCd]
    · push Not at h
      rw [hsame k kc hk kcB d h]; simp
  have sδ : ∀ d, Summable (fun a : Ref => w a * (e a.1.1 d - e kc d)) := by
    intro d
    refine Summable.of_norm_bounded (((hdisc d).1.mul_left Cw).add hws.summable) fun a => ?_
    change ‖w a * (e a.1.1 d - e kc d)‖ ≤ Cw * F d a + w a
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 a)]
    by_cases h : Ret a
    · have h1 := mul_le_mul_of_nonneg_left (one _ (hRet a h) d) (hw0 a)
      have h2 := mul_nonneg hCw (F0 d a)
      linarith
    · have h1 : w a * |e a.1.1 d - e kc d| ≤ (Cw * V a.1.1) * (1 + |e a.1.1 d - e kc d|) :=
        mul_le_mul (hwV a) (by linarith) (abs_nonneg _) (mul_nonneg hCw (hV _))
      rw [Fn d a h, ← mul_assoc]
      linarith [hw0 a]
  have se : ∀ d, Summable (fun a : Ref => w a * e a.1.1 d) := fun d =>
    ((sδ d).add (hws.summable.mul_right (e kc d))).congr fun a => by ring
  have Te : ∀ d, ∑' a, w a * e a.1.1 d = (∑' a, w a * (e a.1.1 d - e kc d)) + e kc d := by
    intro d
    have : (fun a : Ref => w a * e a.1.1 d)
        = fun a => w a * (e a.1.1 d - e kc d) + w a * e kc d := by funext a; ring
    rw [this, (sδ d).tsum_add (hws.summable.mul_right _), tsum_mul_right, hws.tsum_eq, one_mul]
  have two : ∀ (h : Ref → ℝ) (c u : ℝ) (d d' : Fin 4), 0 ≤ c →
      (∀ a, |h a| ≤ u * w a + c * (F d a + F d' a)) →
      Summable h ∧ |∑' a, h a| ≤ u + c * (2 * (M2 * β)) := by
    intro h c u d d' hc hb
    have s1 : Summable (fun a => F d a + F d' a) := (hdisc d).1.add (hdisc d').1
    refine dom ((hws.summable.mul_left u).add (s1.mul_left c)) hb ?_
    have e1 : ∑' a, (F d a + F d' a) ≤ 2 * (M2 * β) := by
      have : ∑' a, (F d a + F d' a) = (∑' a, F d a) + ∑' a, F d' a := (hdisc d).1.tsum_add (hdisc d').1
      rw [this, two_mul]
      exact add_le_add (hdisc d).2 (hdisc d').2
    rw [(hws.summable.mul_left u).tsum_add (s1.mul_left c), tsum_mul_left, tsum_mul_left, hws.tsum_eq,
      mul_one]
    have := mul_le_mul_of_nonneg_left e1 hc
    linarith
  obtain ⟨r0, C, -, hC0, hval, hcur, -, -⟩ := hgr g hg
  have Se : ∀ k, InBall n kc k → ∑ d ∈ g, e k d = ∑ d ∈ g, r0 d := by
    intro k hk
    rcases hval k hk with h1 | h1
    · exact Finset.sum_congr rfl h1
    · rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hC0, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨i, j, hij, hgij⟩ := Finset.card_eq_two.1 (hcard g hg)
    have b1 := (two (fun a => w a * ((e a.1.1 i - e kc i) + (e a.1.1 j - e kc j))) Cw 0 i j hCw
      (fun a => by
        rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (hw0 a)]
        by_cases h : Ret a
        · have h0 : (e a.1.1 i - e kc i) + (e a.1.1 j - e kc j) = 0 := by
            have h1 := Se _ (hRet a h)
            have h2 := Se kc kcB
            rw [hgij, Finset.sum_pair hij, Finset.sum_pair hij] at h1 h2
            linarith
          rw [h0, abs_zero, mul_zero]
          exact mul_nonneg hCw (add_nonneg (F0 i a) (F0 j a))
        · rw [Fn i a h, Fn j a h, ← mul_add, ← mul_assoc]
          refine mul_le_mul (hwV a) ?_ (abs_nonneg _) (mul_nonneg hCw (hV _))
          exact (abs_add_le _ _).trans (by linarith))).2
    have ha : XE i + XE j = e kc i + e kc j + (cor i + cor j) := by
      have h0 : ∑ d ∈ g, (XE d - cor d) = ∑ d ∈ g, r0 d := by
        rcases hcur with h1 | h1
        · exact Finset.sum_congr rfl h1
        · rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib, hC0, add_zero]
      rw [← Se kc kcB, hgij, Finset.sum_pair hij, Finset.sum_pair hij] at h0
      linarith
    have hs : ∑' a, w a * ((e a.1.1 i - e kc i) + (e a.1.1 j - e kc j))
        = (∑' a, w a * (e a.1.1 i - e kc i)) + ∑' a, w a * (e a.1.1 j - e kc j) := by
      rw [← (sδ i).tsum_add (sδ j)]; exact tsum_congr fun a => by ring
    rw [hs] at b1
    rw [hgij, Finset.sum_pair hij, Te i, Te j]
    set A := ∑' a, w a * (e a.1.1 i - e kc i)
    set A' := ∑' a, w a * (e a.1.1 j - e kc j)
    have hx : XE i - (A + e kc i) + (XE j - (A' + e kc j)) = (cor i + cor j) - (A + A') := by linarith
    have hc2 : |cor i + cor j| ≤ 2 * err := (abs_add_le _ _).trans (by linarith [hcor i, hcor j])
    have h2 := fin (2 * Cw * M2) 2 β (by linarith) (by linarith) hβ
    rw [hx]
    refine (abs_sub _ _).trans ?_
    linarith
  · rcases pair_cases g (hcard g hg) with ⟨d, hd⟩ | ⟨d, hd⟩
    · set z0 := ∑ x ∈ g, r0 x
      let ι : Z2 → Ref := fun k => ⟨(k, k), fun i => Or.inl (sub_self _)⟩
      have inj : Function.Injective ι := fun a b h => congrArg (fun c : Ref => c.1.1) h
      have s1 : Summable (fun a => F d a + F (d + 1) a) := (hdisc d).1.add (hdisc (d + 1)).1
      have hb : ∀ k, V k * |e k d + e k (d + 1) - z0| ≤ F d (ι k) + F (d + 1) (ι k) := by
        intro k
        by_cases hk : InBall n kc k
        · have h1 := Se k hk
          rw [hd, Finset.sum_pair (ne_succ d)] at h1
          have h0 : e k d + e k (d + 1) - z0 = 0 := by linarith
          rw [h0, abs_zero, mul_zero]
          exact add_nonneg (F0 _ _) (F0 _ _)
        · have hn : ¬ Ret (ι k) := fun h => hk (hRet _ h)
          rw [Fn _ _ hn, Fn _ _ hn]
          change V k * _ ≤ V k * (1 + |e k d - e kc d|) + V k * (1 + |e k (d + 1) - e kc (d + 1)|)
          rw [← mul_add]
          refine mul_le_mul_of_nonneg_left ?_ (hV k)
          have h2 := Se kc kcB
          rw [hd, Finset.sum_pair (ne_succ d)] at h2
          have h0 : e k d + e k (d + 1) - z0
              = (e k d - e kc d) + (e k (d + 1) - e kc (d + 1)) := by linarith
          rw [h0]
          exact (abs_add_le _ _).trans (by linarith)
      have sG : Summable (fun k => V k * |e k d + e k (d + 1) - z0|) :=
        Summable.of_nonneg_of_le (fun k => mul_nonneg (hV k) (abs_nonneg _)) hb (s1.comp_injective inj)
      have hS : ∑' k, V k * |e k d + e k (d + 1) - z0| ≤ 2 * (M2 * β) := by
        refine (sG.tsum_le_tsum_of_inj ι inj (fun c _ => add_nonneg (F0 _ c) (F0 _ c)) hb s1).trans ?_
        have : ∑' a, (F d a + F (d + 1) a) = (∑' a, F d a) + ∑' a, F (d + 1) a :=
          (hdisc d).1.tsum_add (hdisc (d + 1)).1
        rw [this, two_mul]
        exact add_le_add (hdisc d).2 (hdisc (d + 1)).2
      have h1 := htr2 z0 d
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hS hσ) (le_refl err)) hM4
      have h3 := fin (M4 * (2 * M2)) M4 (σ2 * β) (by nlinarith) (by nlinarith) (mul_nonneg hσ hβ)
      have hsum : ∑ x ∈ g, (Et x - ∑' a, w a * e a.1.1 x)
          = (Et d - ∑' a, w a * e a.1.1 d) + (Et (d + 1) - ∑' a, w a * e a.1.1 (d + 1)) := by
        rw [hd, Finset.sum_pair (ne_succ d)]
      rw [hsum]
      linarith
    · have sumT : ∑ x : Fin 4, ∑' a, w a * e a.1.1 x = 0 := by
        rw [← Summable.tsum_finsetSum (fun x _ => se x)]
        simp_rw [← Finset.mul_sum, he0, mul_zero, tsum_zero]
      have all : ∑ x : Fin 4, (Et x - ∑' a, w a * e a.1.1 x) = 0 := by
        rw [Finset.sum_sub_distrib, hEt, sumT, sub_zero]
      have off : ∀ d' : Fin 4, d' = d + 1 ∨ d' = d + 3 → ∀ g' ∈ G,
          (∃ c c' : Ref, Ret c ∧ Ret c' ∧ ∃ x ∈ g', e c.1.1 x ≠ e c'.1.1 x) → d' ∉ g' := by
        intro d' hd' g' hg' _ hmem
        have ne : g' ≠ g := by
          rintro rfl
          rw [hd] at hmem
          rcases hd' with rfl | rfl
          · exact (off_pair d).1 hmem
          · exact (off_pair d).2 hmem
        have dis := hdisj g' hg' g hg ne
        rw [hd] at dis
        have hg'' := cross d g' (hcard g' hg') dis (by
          rcases hd' with rfl | rfl
          · exact Or.inl hmem
          · exact Or.inr hmem)
        have m1 : ({d, d + 2} : Finset (Fin 4)) ∈ G := hd ▸ hg
        have m2 : ({d + 1, d + 3} : Finset (Fin 4)) ∈ G := hg'' ▸ hg'
        rcases straight d with ⟨a1, a2⟩ | ⟨a1, a2⟩
        · exact hstr ⟨a1 ▸ m1, a2 ▸ m2⟩
        · exact hstr ⟨a2 ▸ m2, a1 ▸ m1⟩
      have h1 := hout (d + 1) (off _ (Or.inl rfl))
      have h3 := hout (d + 3) (off _ (Or.inr rfl))
      have hsp := sum_split (fun x => Et x - ∑' a, w a * e a.1.1 x) d
      rw [all] at hsp
      have hsum : ∑ x ∈ g, (Et x - ∑' a, w a * e a.1.1 x)
          = -((Et (d + 1) - ∑' a, w a * e a.1.1 (d + 1))
              + (Et (d + 3) - ∑' a, w a * e a.1.1 (d + 3))) := by
        rw [hd, Finset.sum_pair (ne_opp d)]; linarith
      have h4 : (2 * M3) * (σ2 * β + err) ≤ K * (σ2 * β + err) :=
        mul_le_mul_of_nonneg_right (by linarith) (add_nonneg (mul_nonneg hσ hβ) herr)
      rw [hsum, abs_neg]
      refine (abs_add_le _ _).trans ?_
      linarith
  · intro d hd d' hd'
    have hpr := hpair g hg hvar
    obtain ⟨c, -, hc, -⟩ := hvar
    have rr : ∀ a x, |r a x - r c x| ≤ 3 * (1 + |e a.1.1 x - e kc x|) := by
      intro a x
      have h1 := abs_le.1 (hp a x)
      have h2 := abs_le.1 (hp c x)
      have h3 := abs_le.1 (one _ (hRet c hc) x)
      have h4 := le_abs_self (e a.1.1 x - e kc x)
      have h5 := neg_abs_le (e a.1.1 x - e kc x)
      have h6 := abs_nonneg (e a.1.1 x - e kc x)
      rw [hr, hr, abs_le]
      constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
    constructor
    · set z0 := r c d - r c d' with hz
      have b := (two (fun a => V a.1.1 * |r a d - r a d' - z0|) 3 0 d d' (by norm_num) (fun a => by
        rw [zero_mul, zero_add, abs_mul, abs_of_nonneg (hV _), abs_abs]
        by_cases h : Ret a
        · have h0 : r a d - r a d' - z0 = 0 := by
            rw [hz, (hpr a c h hc d hd d' hd').1, sub_self]
          rw [h0, abs_zero, mul_zero]
          exact mul_nonneg (by norm_num) (add_nonneg (F0 d a) (F0 d' a))
        · rw [Fn d a h, Fn d' a h]
          have h0 : r a d - r a d' - z0 = (r a d - r c d) - (r a d' - r c d') := by rw [hz]; ring
          have h1 : |r a d - r a d' - z0|
              ≤ 3 * ((1 + |e a.1.1 d - e kc d|) + (1 + |e a.1.1 d' - e kc d'|)) := by
            rw [h0]
            refine (abs_sub _ _).trans ?_
            linarith [rr a d, rr a d']
          have h2 := mul_le_mul_of_nonneg_left h1 (hV a.1.1)
          linarith)).2
      have hS : ∑' a : Ref, V a.1.1 * |r a d - r a d' - z0| ≤ 6 * (M2 * β) := by
        refine (le_abs_self _).trans (b.trans (le_of_eq (by ring)))
      have h1 := htr4 z0 d d'
      have h2 := mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left hS hσ) (le_refl err)) hM4
      have h3 := fin (M4 * (6 * M2)) M4 (σ2 * β) (by nlinarith) (by nlinarith) (mul_nonneg hσ hβ)
      linarith
    · have sr : ∀ x, Summable (fun a : Ref => w a * r a x) := by
        intro x
        have sp : Summable (fun a : Ref => w a * p a x) := by
          refine Summable.of_norm_bounded hws.summable fun a => ?_
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hw0 a)]
          exact mul_le_of_le_one_right (hw0 a) (hp a x)
        exact (sp.sub ((se x).div_const 2)).congr fun a => by rw [hr]; ring
      have H : HasSum (fun a => w a * ((rt d - r a d) - (rt d' - r a d')))
          ((rt d - ∑' a, w a * r a d) - (rt d' - ∑' a, w a * r a d')) := by
        have h0 := (hws.mul_right (rt d - rt d')).sub ((sr d).hasSum.sub (sr d').hasSum)
        have e2 : (1 : ℝ) * (rt d - rt d') - ((∑' a, w a * r a d) - ∑' a, w a * r a d')
            = (rt d - ∑' a, w a * r a d) - (rt d' - ∑' a, w a * r a d') := by ring
        rw [e2] at h0
        exact h0.congr_fun (fun a => by ring)
      have b := (two (fun a => w a * ((rt d - r a d) - (rt d' - r a d'))) (Cw * (M1 + 3)) err d d'
        (mul_nonneg hCw (by linarith)) (fun a => by
        rw [abs_mul, abs_of_nonneg (hw0 a)]
        have q1 := mul_nonneg (mul_nonneg hCw (show (0 : ℝ) ≤ M1 + 3 by linarith))
          (add_nonneg (F0 d a) (F0 d' a))
        by_cases h : Ret a
        · have h0 : |(rt d - r a d) - (rt d' - r a d')| ≤ err := by
            have h1 := (hpr a c h hc d hd d' hd').2
            have h2 : (rt d - r a d) - (rt d' - r a d') = cor d' / 2 - cor d / 2 := by linarith
            rw [h2]
            refine (abs_sub _ _).trans ?_
            rw [abs_div, abs_div, abs_two]
            linarith [hcor d, hcor d']
          have h3 := mul_le_mul_of_nonneg_left h0 (hw0 a)
          linarith
        · rw [Fn d a h, Fn d' a h] at q1 ⊢
          set u := |e a.1.1 d - e kc d|
          set v := |e a.1.1 d' - e kc d'|
          have hu : 0 ≤ u := abs_nonneg _
          have hv : 0 ≤ v := abs_nonneg _
          have h0 : |(rt d - r a d) - (rt d' - r a d')| ≤ (M1 + 3) * ((1 + u) + (1 + v)) := by
            have h1 : (rt d - r a d) - (rt d' - r a d')
                = ((rt d - r c d) - (rt d' - r c d')) - ((r a d - r c d) - (r a d' - r c d')) := by ring
            rw [h1]
            refine (abs_sub _ _).trans ?_
            have h2 := (abs_sub (rt d - r c d) (rt d' - r c d')).trans
              (add_le_add (hnear c hc d) (hnear c hc d'))
            have h3 := (abs_sub (r a d - r c d) (r a d' - r c d')).trans (add_le_add (rr a d) (rr a d'))
            nlinarith [mul_nonneg hM1 (add_nonneg hu hv)]
          have h3 := mul_le_mul (hwV a) h0 (abs_nonneg _) (mul_nonneg hCw (hV _))
          have h4 := mul_nonneg herr (hw0 a)
          linarith)).2
      rw [H.tsum_eq] at b
      have h2 := fin (2 * Cw * (M1 + 3) * M2) 1 β (by linarith) (by linarith) hβ
      linarith

private lemma pdir_le (d t : Fin 4) : |pdir d t| ≤ 1 := by
  unfold pdir
  have h : (((d - t : Fin 4).val : ℝ)) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ (d - t).isLt
  have h0 : (0 : ℝ) ≤ ((d - t : Fin 4).val : ℝ) := Nat.cast_nonneg _
  rw [abs_le]; constructor <;> linarith

end K2Group

open K2Group in
/-- The estimate on a group where the retained references vary. -/
theorem k2_group_holds : k2_group := by
  intro hpairF hnear hdisc hout htr hwU _ hcorr c0 Cu Cst C hc0 hCst
  obtain ⟨Cw, hCw, hw⟩ := hwU
  obtain ⟨K1, σ1, hσ1, H1⟩ := hnear c0 Cu Cst hc0 hCst
  obtain ⟨K2, σ2, hσ2, H2⟩ := hdisc c0 Cu hc0
  obtain ⟨K3, σ3, hσ3, H3⟩ := hout c0 Cu Cst C hc0 hCst
  obtain ⟨K4, σ4, hσ4, H4⟩ := htr c0 Cu Cst C hc0 hCst
  have h5pos : (0 : ℝ) < 1 / (2 * (Cst + 1)) := by positivity
  refine ⟨10 + 2 * Cw * max K2 0 + max K4 0 * (2 * max K2 0 + 1) + 2 * max K3 0
      + max K4 0 * (6 * max K2 0 + 1) + 2 * Cw * (max K1 0 + 3) * max K2 0,
    min σ1 (min σ2 (min σ3 (min σ4 (min 1 (1 / (2 * (Cst + 1))))))),
    lt_min hσ1 (lt_min hσ2 (lt_min hσ3 (lt_min hσ4 (lt_min one_pos h5pos)))), fun σ hσ hσle => ?_⟩
  simp only [le_min_iff] at hσle
  obtain ⟨s1, s2, s3, s4, s5, s6⟩ := hσle
  obtain ⟨Q1, G1⟩ := H1 σ hσ s1
  obtain ⟨Q2, G2⟩ := H2 σ hσ s2
  obtain ⟨Q3, G3⟩ := H3 σ hσ s3
  obtain ⟨Q4, G4⟩ := H4 σ hσ s4
  have hCs : Cst * σ ^ 2 ≤ 1 / 2 := by
    rw [le_div_iff₀ (by positivity)] at s6
    have : σ ^ 2 ≤ σ := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left this hCst]
  refine ⟨max Q1 (max Q2 (max Q3 (max Q4 1))), fun one lam q m hA hQ T R hU => ?_⟩
  simp only [max_le_iff] at hQ
  obtain ⟨t1, t2, t3, t4, t5⟩ := hQ
  have hq : q ≠ 0 := by
    rintro rfl
    have h0 : toC (0 : Z2) = 0 := by apply Complex.ext <;> simp [toC]
    rw [h0, norm_zero] at t5
    linarith
  intro θ B X x n hAt
  dsimp only
  intro G hGr s hs F g hg hvar
  obtain ⟨⟨hsys, hx, hnb, -⟩, -⟩ := id hAt
  set ζ := zetaAt T lam θ x with hζ
  have hwk := hw Cst σ hCst hσ s5 hCs s one ζ
  obtain ⟨hw1, hw2, -, -, -, hw6⟩ := hwk
  have hall : Allowed s 1 := Or.inr ⟨rfl, by rcases hs with rfl | rfl <;> intro h <;> cases h⟩
  have hsv : 0 ≤ sval σ s := by
    rcases hs with rfl | rfl
    · exact hσ.le
    · exact zero_le_one
  have supp : ∀ f : Z2 × Z2 → ℝ,
      Function.support (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2 * f a)
        ⊆ {a | Compatible a.1 a.2} := by
    intro f a ha
    by_contra h
    exact ha (by simp [(hw1 a.1 a.2).2 h])
  have hws : HasSum (fun a : Ref => wt_a Cst σ s one ζ a.1.1 a.1.2) 1 := by
    have hsub : Function.support (fun a : Z2 × Z2 => wt_a Cst σ s one ζ a.1 a.2)
        ⊆ {a | Compatible a.1 a.2} := by
      have := supp (fun _ => 1)
      simpa using this
    exact (hasSum_subtype_iff_of_support_subset hsub).2 hw2
  have hT : ∀ d, Etil T Cst σ s one ζ x d
      = ∑' a : Ref, wt_a Cst σ s one ζ a.1.1 a.1.2 * stepVal (T.E ζ a.1.1) x d := fun d =>
    (tsum_subtype_eq_of_support_subset (supp (fun a => stepVal (T.E ζ a.1) x d))).symm
  have hR : ∀ d, rftil T R Cst σ s one ζ x d
      = ∑' a : Ref, wt_a Cst σ s one ζ a.1.1 a.1.2 * rfRef T R ζ x a.1.1 a.1.2 d := fun d =>
    (tsum_subtype_eq_of_support_subset (supp (fun a => rfRef T R ζ x a.1 a.2 d))).symm
  have hβ : 0 ≤ ballBeta T R X lam ζ x n :=
    add_nonneg (Real.exp_pos _).le (tsum_nonneg fun a =>
      mul_nonneg (Real.exp_pos _).le (lossS_nonneg T R X hq hcorr lam θ B x hsys hx hnb _ _))
  have herr : 0 ≤ epsOf lam q m / NN q := div_nonneg (norm_nonneg _) (Complex.normSq_nonneg _)
  have hEt : ∑ d : Fin 4, stepVal F.Et x d = 0 := by
    rw [Fin.sum_univ_four]
    change (F.Fs x - F.Fs (x - unitStep 1)) + (F.Fs (x - unitStep 0) - F.Fs x)
      + -(F.Fs (x - unitStep 0) - F.Fs (x - unitStep 0 - unitStep 1))
      + -(F.Fs (x - unitStep 1 - unitStep 0) - F.Fs (x - unitStep 1)) = 0
    rw [sub_right_comm x (unitStep 0) (unitStep 1)]
    ring
  have hY : ∀ d, (∀ g ∈ G, VariesOn T R X lam ζ x n g → d ∉ g) →
      |stepVal F.Et x d - Etil T Cst σ s one ζ x d|
        ≤ max K3 0 * (σ ^ 2 * ballBeta T R X lam ζ x n + epsOf lam q m / NN q) := by
    intro d hd
    have h := (G3 one lam q m hA t3 T R hU θ B X x n hAt G hGr s hs F d hd).2.1
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_left _ _)
      (add_nonneg (mul_nonneg (sq_nonneg _) hβ) herr))
  have mono : ∀ S : ℝ, 0 ≤ S → K4 * (σ ^ 2 * S + epsOf lam q m / NN q)
      ≤ max K4 0 * (σ ^ 2 * S + epsOf lam q m / NN q) := fun S hS =>
    mul_le_mul_of_nonneg_right (le_max_left _ _) (add_nonneg (mul_nonneg (sq_nonneg _) hS) herr)
  have key := core n (kstar ζ) (fun k d => stepVal (T.E ζ k) x d) (fun d => stepVal X.E x d)
    (corr lam q m) (rfTrue X x) (fun d => stepVal F.Et x d) (F.rft x) G
    (Retained T R X lam ζ x n) (fun k => Wtail 1 ζ (toC k))
    (fun a => wt_a Cst σ s one ζ a.1.1 a.1.2) (fun a => rfRef T R ζ x a.1.1 a.1.2)
    (fun a d => pdir d (R.Ta a.1.1 a.1.2 x)) (σ ^ 2) (ballBeta T R X lam ζ x n)
    (epsOf lam q m / NN q) Cw (max K1 0) (max K2 0) (max K3 0) (max K4 0)
    (sq_nonneg _) hβ herr hCw.le (le_max_right _ _) (le_max_right _ _) (le_max_right _ _) (le_max_right _ _)
    hGr (fun a h => h.1) (fun k => (Real.exp_pos _).le) (fun a => (hw1 _ _).1)
    (fun a => by
      have h := (hw6 1 hall).1 a.1.1 a.1.2
      exact le_trans (le_add_of_nonneg_right (mul_nonneg hsv (norm_nonneg _))) h)
    hws (fun a d => rfl) (fun a d => pdir_le _ _)
    (fun d => by
      have h := G2 one lam q m hA t2 T R hU θ B X x n hAt d
      dsimp only at h
      rw [← hζ] at h
      obtain ⟨hsum, hle⟩ := h
      constructor
      · exact summable_subtype_iff_indicator.1 hsum
      · rw [← tsum_subtype]
        exact hle.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hβ))
    (fun a ha d => by
      have h := G1 one lam q m hA t1 T R hU θ B X x hAt.1 s hs
      dsimp only at h
      rw [← hζ] at h
      exact ((h.1 a ha.2 d).2).trans (le_max_left _ _))
    (fun g' hg' hv a b ha hb d hd d' hd' =>
      (hpairF q m T R hq lam θ B X x n hAt).1 G hGr g' hg' hv a b ha hb d hd d' hd')
    (fun d => (hcorr q m T hq lam θ x 0 0).2.2.1 d) hEt
    (fun k => (hcorr q m T hq lam θ x k k).2.2.2.2 ζ)
    (fun d hd => by
      rw [← hT]
      exact hY d hd)
    (fun z0 d => by
      have h := (G4 one lam q m hA t4 T R hU θ s hs F x z0).2.1 d
      dsimp only at h
      rw [← hζ] at h
      rw [← hT, ← hT]
      exact h.trans (mono _ (tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))))
    (fun z0 d d' => by
      have h := (G4 one lam q m hA t4 T R hU θ s hs F x z0).2.2.2 d d'
      dsimp only at h
      rw [← hζ] at h
      rw [← hR, ← hR]
      exact h.trans (mono _ (tsum_nonneg fun k => mul_nonneg (Real.exp_pos _).le (abs_nonneg _))))
    g hg hvar _ rfl
  simp only [← hT, ← hR] at key
  exact key

#print axioms k2_group_holds

end FinalRotors
