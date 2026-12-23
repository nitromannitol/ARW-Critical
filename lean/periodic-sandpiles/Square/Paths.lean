import Square.Basic

/-!
Signed crossing counts. These are taken on finite nearest-neighbor
walks, with no assumption that the walk is simple or monotone.
-/

namespace Square

def Adj (a b : Site) : Prop :=
  (a.1 = b.1 ∧ (a.2 + 1 = b.2 ∨ b.2 + 1 = a.2)) ∨
  (a.2 = b.2 ∧ (a.1 + 1 = b.1 ∨ b.1 + 1 = a.1))

inductive Reach (g : Height) (o : Site) : Site → Prop
| start (h : g o ≤ 0) : Reach g o o
| step {x y} (h : Reach g o x) (a : Adj x y) (hy : g y ≤ 0) : Reach g o y

variable {g : Height} {o x y a b : Site}

lemma Reach.le (h : Reach g o x) : g x ≤ 0 := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

def High (g : Height) (o : Site) : Prop :=
  ∀ h : ℤ, ∃ x, Reach g o x ∧ h < x.2

/-- A is on the left when the open half-line strictly to its left
contains no nonpositive point. We do not assert that A itself is positive. -/
def Left (g : Height) (x : Site) : Prop :=
  ∀ z, g z ≤ 0 → z.2 = x.2 → x.1 ≤ z.1

def Right (g : Height) (x : Site) : Prop :=
  ∀ z, g z ≤ 0 → z.2 = x.2 → z.1 < x.1

def above (z x : Site) : ℤ := if x.2 < z.2 then 1 else 0
def corner (z x : Site) : ℤ := if z.2 = x.2 ∧ z.1 < x.1 then 1 else 0

/-- Signed crossing of the horizontal half-line at height x.2 + 1/2. -/
def cross (a b x : Site) : ℤ :=
  if a.1 < x.1 then above b x - above a x else 0

lemma lt_or_gt_of_pos (ha : g a ≤ 0) (hx : 0 < g x) :
    a.1 ≠ x.1 ∨ a.2 ≠ x.2 := by
  by_contra! h
  have he : a = x := Prod.ext h.1 h.2
  rw [he] at ha
  omega

lemma cross_left (had : Adj a b) (ha : g a ≤ 0) (hb : g b ≤ 0)
    (h : Left g x) : cross a b x = 0 := by
  have hl := h a ha
  have hr := h b hb
  unfold cross above
  unfold Adj at had
  split_ifs <;> omega

lemma cross_right (had : Adj a b) (ha : g a ≤ 0) (hb : g b ≤ 0)
    (h : Right g x) : cross a b x = above b x - above a x := by
  have hl := h a ha
  have hr := h b hb
  unfold cross above
  unfold Adj at had
  split_ifs <;> omega

lemma cross_horiz (had : Adj a b) (ha : g a ≤ 0) (hb : g b ≤ 0)
    (hx : 0 < g x) : cross a b (x+e₁) = cross a b x := by
  have hl := lt_or_gt_of_pos ha hx
  have hr := lt_or_gt_of_pos hb hx
  simp only [cross,above,e₁,Prod.fst_add,Prod.snd_add,add_zero]
  unfold Adj at had
  split_ifs <;> omega

lemma cross_vert (had : Adj a b) (ha : g a ≤ 0) (hb : g b ≤ 0)
    (hx : 0 < g x) :
    cross a b (x-e₂) - cross a b x = corner b x - corner a x := by
  have hl := lt_or_gt_of_pos ha hx
  have hr := lt_or_gt_of_pos hb hx
  simp only [cross,corner,above,e₂,Prod.fst_sub,Prod.snd_sub,sub_zero]
  unfold Adj at had
  split_ifs <;> omega

structure Counts (g : Height) (o z : Site) (c : Site → ℤ) : Prop where
  left : ∀ x, Left g x → c x = 0
  right : ∀ x, Right g x → c x = above z x - above o x
  horizontal : ∀ x, 0 < g x → c (x+e₁) = c x
  vertical : ∀ x, 0 < g x → c (x-e₂) - c x = corner z x - corner o x

lemma Reach.counts (h : Reach g o x) : ∃ c, Counts g o x c := by
  induction h with
  | start h =>
    refine ⟨fun _ => 0,?_⟩
    constructor <;> intros <;> simp
  | @step a b h adj hb ih =>
    obtain ⟨c,hc⟩ := ih
    refine ⟨fun x => c x + cross a b x,?_⟩
    constructor
    · intro x hx
      rw [hc.left x hx,cross_left adj h.le hb hx,add_zero]
    · intro x hx
      rw [hc.right x hx,cross_right adj h.le hb hx]
      omega
    · intro x hx
      rw [hc.horizontal x hx,cross_horiz adj h.le hb hx]
    · intro x hx
      linarith only [hc.vertical x hx,cross_vert adj h.le hb hx]

end Square

