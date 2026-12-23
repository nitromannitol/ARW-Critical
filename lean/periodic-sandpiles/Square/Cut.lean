import Square.Paths
import Square.Shape

/-!
The two labels are defined by eventual agreement with the signed count 1.
Convergence of the counts at every vertex is unnecessary.
-/

noncomputable section
namespace Square
open Filter

variable {g : Height} {o x : Site}

structure Labels (g : Height) (o : Site) (p : Site → Prop) : Prop where
  left : ∀ x, Left g x → ¬ p x
  right : ∀ x, o.2 < x.2 → Right g x → p x
  horizontal : ∀ x, 0 < g x → (p (x+e₁) ↔ p x)
  vertical : ∀ x, o.2 < x.2 → 0 < g x → (p (x-e₂) ↔ p x)

theorem High.labels (h : High g o) : ∃ p, Labels g o p := by
  have paths (i : ℤ) : ∃ z c, i < z.2 ∧ Counts g o z c := by
    obtain ⟨z,hr,hz⟩ := h i
    obtain ⟨c,hc⟩ := hr.counts
    exact ⟨z,c,hz,hc⟩
  choose z c hz hc using paths
  let p (x : Site) := ∀ᶠ i in atTop, c i x = 1
  refine ⟨p,?_⟩
  constructor
  · intro x hx hp
    obtain ⟨i,hi⟩ := hp.exists
    have h0 := (hc i).left x hx
    omega
  · intro x hx hr
    unfold p
    filter_upwards [eventually_gt_atTop x.2] with i hi
    rw [(hc i).right x hr]
    have h₁ := hz i
    unfold above
    split_ifs <;> omega
  · intro x hx
    apply eventually_congr
    filter_upwards with i
    rw [(hc i).horizontal x hx]
  · intro x hox hx
    apply eventually_congr
    filter_upwards [eventually_gt_atTop x.2] with i hi
    have h₁ := hz i
    have h₂ := (hc i).vertical x hx
    unfold corner at h₂
    split_ifs at h₂ <;> omega

def Dom (g v : Height) : Prop :=
  ∀ x, 0 ≤ v x ∧ v x ≤ max (g x) 0

structure Piece [wt : Weights] [D : Parameters] (g v : Height) (o : Site) (d : ℝ) : Prop where
  dom : Dom g v
  sub : ∀ x : Site, o.2 < x.2 → 0 ≤ lap v x
  side : ∀ x : Site, o.2 < x.2 → 0 < v x →
    ∃ a, g a ≤ 0 ∧ a.2 = x.2 ∧ 0 ≤ d * (s x - s a)

open scoped Classical in
def cut (g : Height) (p : Site → Prop) (x : Site) : ℤ :=
  if p x then max (g x) 0 else 0

lemma cut_dom (g : Height) (p : Site → Prop) : Dom g (cut g p) := by
  intro x
  unfold cut
  split <;> omega

lemma cut_pos {p : Site → Prop} (h : 0 < cut g p x) : p x ∧ 0 < g x ∧ cut g p x = g x := by
  unfold cut at *
  split at h <;> simp_all
  omega

lemma cut_subH [wt : Weights] (hc : SubH g) {p : Site → Prop}
    (h₁ : ∀ z : Site, 0 < g z → (p (z+e₁) ↔ p z))
    (h₂ : ∀ z : Site, o.2 < z.2 → 0 < g z → (p (z-e₂) ↔ p z))
    (x : Site) (hox : o.2 < x.2) : 0 ≤ lap (cut g p) x := by
  have hn := cut_dom g p
  by_cases h : 0 < cut g p x
  · obtain ⟨hp,hg,he⟩ := cut_pos h
    have hh (z : Site) (hw : 0 < g z → p z) : g z ≤ cut g p z := by
      unfold cut
      split <;> by_contra! hf <;> first | omega | exact absurd (hw hf) (by assumption)
    have a := hh (x+e₁) (fun _ => (h₁ x hg).mpr hp)
    have b := hh (x-e₁) (fun hl => (h₁ _ hl).mp (by simpa))
    have c := hh (x+e₂) (fun hl =>
      (h₂ _ (by simpa [e₂] using (show o.2 < x.2 + 1 by omega)) hl).mp (by simpa))
    have d := hh (x-e₂) (fun _ => (h₂ x hox hg).mpr hp)
    exact (hc x).trans (lap_mono he.symm a b c d)
  · have h0 : cut g p x = 0 := le_antisymm (not_lt.mp h) (hn x).1
    apply lap_at_min <;> rw [h0] <;> exact (hn _).1

theorem split_path [wt : Weights] [D : Parameters] (hg : SubH g) (h : High g o) :
    ∃ u v : Height, Piece g u o 1 ∧ Piece g v o (-1) ∧
      ∀ x, g x ≤ max (u x) (v x) := by
  obtain ⟨p,hp⟩ := h.labels
  refine ⟨cut g p, cut g (fun z => ¬ p z), ?_, ?_, ?_⟩
  · refine ⟨cut_dom _ _, cut_subH hg hp.horizontal hp.vertical,?_⟩
    intro x _ hx
    have hl : ¬ Left g x := fun hl => hp.left x hl (cut_pos hx).1
    unfold Left at hl
    push Not at hl
    obtain ⟨a,ha,ht,hx'⟩ := hl
    refine ⟨a,ha,ht,?_⟩
    have hh : (a.1:ℝ) < x.1 := by exact_mod_cast hx'
    simp [s,S,ht]
    linarith
  · refine ⟨cut_dom _ _, cut_subH hg
      (fun z hz => not_congr (hp.horizontal z hz))
      (fun z hz hz' => not_congr (hp.vertical z hz hz')),?_⟩
    intro x hox hx
    have hr : ¬ Right g x := fun hr => (cut_pos hx).1 (hp.right x hox hr)
    unfold Right at hr
    push Not at hr
    obtain ⟨a,ha,ht,hx'⟩ := hr
    refine ⟨a,ha,ht,?_⟩
    have hh : (x.1:ℝ) ≤ a.1 := by exact_mod_cast hx'
    simp [s,S,ht]
    linarith
  · intro x
    by_cases he : p x <;> simp [cut,he]

end Square

