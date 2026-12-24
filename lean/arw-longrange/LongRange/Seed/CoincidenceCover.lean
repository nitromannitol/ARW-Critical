/-
The cases of a repeat outside the ancestor subtree (line 144): the step `i` at which the repeat is
made, the ancestor `u` of the repeating vertex in generation `i - h / 2`, its last `h / 2` steps and
the earlier vertex `v`. In each case those last steps are read by nothing which decides `u` and `v`,
so the case has at most the largest value of the `h / 2`-th convolution power of the step law.
-/
import LongRange.Seed.CoincidenceRepeat
import LongRange.Seed.CoincidenceFresh

open MeasureTheory Filter ArwMonotonicity ArwDensity
open scoped ENNReal

namespace ArwLongrange
namespace StageB
namespace Coinc

variable {d : ℕ} (K : Set (Site d)) (h : ℕ)

lemma site_append (ω : List (Fin 2) → Mark d) (u t : List (Fin 2)) :
    site ω (u ++ t)
      = site ω u + ∑ l ∈ Finset.range t.length, (ω (u ++ t.take (l + 1))).2.2 := by
  unfold site
  rw [List.length_append, Finset.sum_range_add]
  congr 1
  · refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [List.take_append_of_le_length (by omega)]
  · refine Finset.sum_congr rfl fun l _ => ?_
    rw [add_assoc, List.take_length_add_append]

/-- The pair `(u, v)` named by a case, if the exploration up to generation `j` has it. -/
def pick {m n : ℕ}
    (σ : Fin n × (Fin m → Fin 2) × (Fin n ⊕ Fin n × words m)) (s : Exploration d) :
    Option (List (Fin 2) × List (Fin 2)) :=
  (s.2[σ.1.1]?).bind fun cu =>
    (Sum.elim (fun b : Fin n => (s.1[b.1]?).map Visit.addr)
      (fun p : Fin n × words m => (s.2[p.1.1]?).bind fun c =>
        if c.1 = cu.1 then none else some (c.1 ++ p.2.1)) σ.2.2).map fun v => (cu.1, v)

lemma pick_spec (ω : List (Fin 2) → Mark d) {j m n : ℕ}
    (σ : Fin n × (Fin m → Fin 2) × (Fin n ⊕ Fin n × words m)) (u v : List (Fin 2))
    (e : pick σ (gen K h ω j) = some (u, v)) :
    u.length = j ∧ (v.length < j ∨ v.take j ≠ u) := by
  simp only [pick, Option.bind_eq_some_iff, Option.map_eq_some_iff] at e
  obtain ⟨cu, hcu, v', hv, he⟩ := e
  obtain ⟨rfl, rfl⟩ := Prod.mk.injEq .. ▸ he
  have hu := (gen_queue K h ω j cu (List.mem_of_getElem? hcu)).1
  refine ⟨hu, ?_⟩
  rcases hσ : σ.2.2 with b | p
  · rw [hσ, Sum.elim_inl, Option.map_eq_some_iff] at hv
    obtain ⟨x, hx, rfl⟩ := hv
    have h1 : entry x ∈ (gen K h ω j).1.map entry :=
      List.mem_map_of_mem (List.mem_of_getElem? hx)
    rw [gen_done, List.mem_reverse] at h1
    exact Or.inl (mem_upto K h ω j _ h1).1
  · rw [hσ, Sum.elim_inr, Option.bind_eq_some_iff] at hv
    obtain ⟨c, hc, hv⟩ := hv
    split_ifs at hv with hne
    obtain rfl := Option.some.inj hv
    have hcl := (gen_queue K h ω j c (List.mem_of_getElem? hc)).1
    exact Or.inr (by rwa [List.take_left' hcl])

/-- A repeat names a case, and the case holds. -/
lemma cover (h2h : 2 ≤ h) (ω : List (Fin 2) → Mark d) (n : ℕ) (hb : ¬ NoOutsideRepeat K h n ω) :
    ∃ i ∈ Finset.Ioc h n, ∃ σ : Fin n × (Fin (h / 2) → Fin 2) × (Fin n ⊕ Fin n × words (h / 2)),
      ∃ u v, pick σ (gen K h ω (i - h / 2)) = some (u, v) ∧
        site ω (u ++ List.ofFn σ.2.1) = site ω v := by
  obtain ⟨i, hih, hin, w, v, hpos, hwl, hQn, hDn, hu, hv⟩ := bad_repeat K h h2h ω n hb
  refine ⟨i, Finset.mem_Ioc.2 ⟨hih, hin⟩, ?_⟩
  set j := i - h / 2 with hj
  set u := w.take j with hudef
  have hul : u.length = j := by rw [hudef, List.length_take]; omega
  have htl : (w.drop j).length = h / 2 := by
    have : h / 2 ≤ h := Nat.div_le_self _ _
    rw [List.length_drop]; omega
  obtain ⟨f, hf⟩ : ∃ f : Fin (h / 2) → Fin 2, List.ofFn f = w.drop j :=
    ⟨fun l => (w.drop j)[l.1]'(by omega), List.ext_getElem (by simp [htl]) (by simp)⟩
  obtain ⟨cu, hcu, hcu1⟩ := List.mem_map.1 hu
  obtain ⟨a, ha, hae⟩ := List.mem_iff_getElem.1 hcu
  have hga : (gen K h ω j).2[a]? = some cu := by rw [List.getElem?_eq_getElem ha, hae]
  have hsite : site ω (u ++ List.ofFn f) = site ω v := by
    rw [hf, hudef, List.take_append_drop, hpos]
  rcases hv with hv | ⟨hjv, hvi, hvq, hne⟩
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hv
    obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.1 hx
    have hgb : (gen K h ω j).1[b]? = some x := by rw [List.getElem?_eq_getElem hb, hbe]
    refine ⟨(⟨a, by omega⟩, f, Sum.inl ⟨b, by omega⟩), u, x.addr, ?_, hsite⟩
    simp [pick, hga, hgb, hcu1]
  · obtain ⟨c, hc, hc1⟩ := List.mem_map.1 hvq
    obtain ⟨b, hb, hbe⟩ := List.mem_iff_getElem.1 hc
    have hgb : (gen K h ω j).2[b]? = some c := by rw [List.getElem?_eq_getElem hb, hbe]
    have ht' : v.drop j ∈ words (h / 2) := mem_words.2 (by rw [List.length_drop]; omega)
    refine ⟨(⟨a, by omega⟩, f, Sum.inr (⟨b, by omega⟩, ⟨_, ht'⟩)), u, v, ?_, hsite⟩
    simp only [pick, hga, hgb, Option.bind_some, Sum.elim_inr, hcu1, hc1, List.take_append_drop]
    rw [ite_eq_right hne]
    rfl

/-- The bound for one case. `τ` is the identity or the change of the old bit at the root. -/
lemma case_le (ν : Measure (Mark d)) [IsProbabilityMeasure ν] (p : Site d → ℝ≥0∞)
    (hp : ∀ z, ν {m | m.2.2 = z} = p z)
    (τ : (List (Fin 2) → Mark d) → List (Fin 2) → Mark d)
    (h2 : ∀ ω c m, c ≠ [] → τ (Function.update ω c m) = Function.update (τ ω) c m)
    (h1 : ∀ ω c, c ≠ [] → τ ω c = ω c)
    (h3 : ∀ ω ω' (j : ℕ), (∀ w : List (Fin 2), w.length ≤ j → ω w = ω' w) →
      ∀ w : List (Fin 2), w.length ≤ j → τ ω w = τ ω' w)
    {j m n : ℕ} (σ : Fin n × (Fin m → Fin 2) × (Fin n ⊕ Fin n × words m))
    (B : ℝ≥0∞) (hB : ∀ y, WalkConv.E p m y ≤ B) :
    Measure.infinitePi (fun _ : List (Fin 2) => ν)
      {ω | ∃ u v, pick σ (gen K h (τ ω) j) = some (u, v) ∧
        site (τ ω) (u ++ List.ofFn σ.2.1) = site (τ ω) v} ≤ B := by
  classical
  set t := List.ofFn σ.2.1 with ht
  have htl : t.length = m := by simp [ht]
  set g : (List (Fin 2) → Mark d) → Option (List (Fin 2) × List (Fin 2)) :=
    fun ω => pick σ (gen K h (τ ω) j) with hg
  have hsite : ∀ ω ω' (w : List (Fin 2)),
      (∀ c : List (Fin 2), c.length ≤ w.length → ω c = ω' c) → site (τ ω) w = site (τ ω') w :=
    fun ω ω' w e => by
      unfold site
      exact Finset.sum_congr rfl fun l _ => by rw [h3 ω ω' _ e _ (List.length_take_le' _ _)]
  refine le_trans (measure_mono ?_) (fresh_le ν p hp (X := List (Fin 2) × List (Fin 2)) g
    (fun x => ?_) (fun x => (List.range m).map fun l => x.1 ++ t.take (l + 1))
    (fun x ω => site (τ ω) x.2 - site (τ ω) x.1) (fun x => ?_) m B hB (fun x ω e => ?_)
    (fun x ω₀ e c hc ω' mk => ?_))
  · rintro ω ⟨u, v, e, hs⟩
    refine ⟨(u, v), e, ?_⟩
    change _ = site (τ ω) v - site (τ ω) u
    rw [← hs, site_append, add_sub_cancel_left, htl, List.map_map]
    change (∑ l ∈ Finset.range m, (ω (u ++ t.take (l + 1))).2.2) = _
    refine Finset.sum_congr rfl fun l hl => ?_
    have : u ++ t.take (l + 1) ≠ [] := by
      intro e
      rw [Finset.mem_range] at hl
      rcases List.take_eq_nil_iff.1 (List.append_eq_nil_iff.1 e).2 with h0 | h0
      · omega
      · rw [h0, List.length_nil] at htl
        omega
    simp [h1 ω _ this]
  · have : Measurable fun ω => decide (g ω = some x) :=
      measurable_of_marks (words j) _ fun ω ω' e => by
        have : gen K h (τ ω) j = gen K h (τ ω') j :=
          gen_congr K h _ _ j (h3 ω ω' j fun w hw => e w (mem_words.2 hw))
        simp only [hg, this]
    convert this (measurableSet_singleton true) using 1
    ext ω; simp
  · refine measurable_of_marks (words x.1.length ∪ words x.2.length) _ fun ω ω' e => ?_
    rw [hsite ω ω' x.2 fun c hc => e c (Finset.mem_union_right _ (mem_words.2 hc)),
      hsite ω ω' x.1 fun c hc => e c (Finset.mem_union_left _ (mem_words.2 hc))]
  · have hu := (pick_spec K h (τ ω) σ x.1 x.2 e).1
    refine ⟨List.Nodup.map_on (fun a ha b hb e => ?_) List.nodup_range, by simp⟩
    rw [List.mem_range] at ha hb
    have := congrArg List.length e
    simp only [List.length_append, List.length_take, htl] at this
    omega
  · obtain ⟨hu, hv⟩ := pick_spec K h (τ ω₀) σ x.1 x.2 e
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hc
    rw [List.mem_range] at hl
    set c := x.1 ++ t.take (l + 1) with hcdef
    have hcl : c.length = j + (l + 1) := by
      rw [hcdef, List.length_append, List.length_take, htl, hu]; omega
    have hc0 : c ≠ [] := fun e => by rw [e] at hcl; simp at hcl
    have hgen : gen K h (τ (Function.update ω' c mk)) j = gen K h (τ ω') j := by
      refine gen_congr K h _ _ j fun w hw => ?_
      rw [h2 _ _ _ hc0, Function.update_of_ne]
      rintro rfl
      omega
    have hnot : ∀ w : List (Fin 2), (w.length ≤ j ∨ w.take j ≠ x.1) →
        site (τ (Function.update ω' c mk)) w = site (τ ω') w := by
      intro w hw
      unfold site
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [h2 _ _ _ hc0, Function.update_of_ne]
      intro e
      have hlen := congrArg List.length e
      rw [List.length_take] at hlen
      rcases hw with hw | hw
      · omega
      · refine hw ?_
        have : (w.take (r + 1)).take j = c.take j := by rw [e]
        rwa [List.take_take, Nat.min_eq_left (by omega), hcdef, List.take_left' hu] at this
    refine ⟨by simp only [hg, hgen], ?_⟩
    rw [hnot x.2 (hv.imp_left le_of_lt), hnot x.1 (Or.inl hu.le)]

end Coinc
end StageB
end ArwLongrange
