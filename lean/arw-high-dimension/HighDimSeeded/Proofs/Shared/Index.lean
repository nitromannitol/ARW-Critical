/-
The indices of the binary heap of potential vertices and the first facts on the exploration,
gathered from the proofs which each had their own copy: generations, parents and children, the
generations as finite sets, the two subtrees of the root and the subtree of a vertex, the
relation "lies in the subtree of", the dependence of the positions and the bits on the marks,
and the basic facts on which vertices exist.
-/
import HighDimSeeded.UpperPieces

set_option autoImplicit false

namespace ArwHighDim.Seeded.Index

open ArwMonotonicity ArwThreshold

variable {d : ℕ}

/-! ## Generations -/

lemma gen_bounds (k : ℕ) : 2 ^ gen k ≤ k + 1 ∧ k + 1 < 2 ^ (gen k + 1) :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero k)).1 rfl

lemma gen_eq (k n : ℕ) (h1 : 2 ^ n ≤ k + 1) (h2 : k + 1 < 2 ^ (n + 1)) : gen k = n :=
  (Nat.log2_eq_iff (Nat.succ_ne_zero k)).2 ⟨h1, h2⟩

lemma gen_eq_iff (k n : ℕ) : gen k = n ↔ 2 ^ n ≤ k + 1 ∧ k + 1 < 2 ^ (n + 1) :=
  Nat.log2_eq_iff (Nat.succ_ne_zero k)

lemma gen_lt_iff (k m : ℕ) : k < 2 ^ m - 1 ↔ gen k < m := by
  unfold gen
  rw [Nat.log2_lt (Nat.succ_ne_zero k)]
  omega

lemma gen_le_iff (k g : ℕ) : gen k ≤ g ↔ k < 2 ^ (g + 1) - 1 := by
  rw [gen_lt_iff]
  omega

lemma le_gen_iff {k m : ℕ} : m ≤ gen k ↔ 2 ^ m ≤ k + 1 := by
  rw [← not_lt, ← gen_lt_iff]
  omega

lemma gen_lt_of_le {k n : ℕ} (hk : gen k ≤ n) : k < 2 ^ (n + 1) := by
  have := (gen_le_iff k n).1 hk
  omega

lemma gen_zero : gen 0 = 0 := gen_eq 0 0 (by norm_num) (by norm_num)

lemma gen_eq_zero {k : ℕ} : gen k = 0 ↔ k = 0 := by
  unfold gen
  rw [Nat.log2_eq_log_two, Nat.log_eq_zero_iff]
  omega

lemma gen_mono {j k : ℕ} (h : j ≤ k) : gen j ≤ gen k :=
  le_gen_iff.2 (le_trans (gen_bounds j).1 (by omega))

lemma gen_child (p c : ℕ) (hc : c < 2) : gen (2 * p + 1 + c) = gen p + 1 := by
  have hb := gen_bounds p
  have h1 : 2 ^ (gen p + 1) = 2 * 2 ^ gen p := by rw [pow_succ]; ring
  have h2 : 2 ^ (gen p + 1 + 1) = 2 * 2 ^ (gen p + 1) := by rw [pow_succ]; ring
  exact gen_eq _ _ (by omega) (by omega)

/-! ## Parents and children -/

lemma parent_le (k : ℕ) : parent k ≤ k := by unfold parent; omega

lemma parent_lt {k : ℕ} (hk : k ≠ 0) : parent k < k := by unfold parent; omega

lemma iterate_parent_le (m k : ℕ) : parent^[m] k ≤ k := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact le_trans (parent_le _) ih

lemma parent_child {k c : ℕ} (hc : c < 2) : parent (2 * k + 1 + c) = k := by
  unfold parent; omega

lemma childNo_child {k c : ℕ} (hc : c < 2) : childNo (2 * k + 1 + c) = c := by
  unfold childNo; omega

lemma childNo_lt (k : ℕ) : childNo k < 2 := by unfold childNo; omega

lemma eq_child {k : ℕ} (hk : k ≠ 0) : k = 2 * parent k + 1 + childNo k := by
  unfold parent childNo; omega

lemma gen_parent (k : ℕ) : gen (parent k) = gen k - 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · decide
  · unfold gen parent
    rw [show (k - 1) / 2 + 1 = (k + 1) / 2 by omega, Nat.log2_eq_log_two, Nat.log2_eq_log_two,
      Nat.log_div_base]

lemma gen_parent_add_one {k : ℕ} (hk : k ≠ 0) : gen k = gen (parent k) + 1 := by
  conv_lhs => rw [eq_child hk]
  rw [gen_child _ _ (childNo_lt k)]

lemma gen_iterate (m k : ℕ) : gen (parent^[m] k) = gen k - m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', gen_parent, ih]
    omega

lemma iterate_parent_gen (j : ℕ) : parent^[gen j] j = 0 :=
  gen_eq_zero.1 (by rw [gen_iterate, Nat.sub_self])

/-! ## Generations as finite sets -/

lemma mem_genSet (k n : ℕ) : k ∈ genSet n ↔ gen k = n := by
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 0 < 2 ^ n := by positivity
  unfold genSet
  rw [Finset.mem_Ico]
  constructor
  · intro h
    exact gen_eq _ _ (by omega) (by omega)
  · rintro rfl
    have hb := gen_bounds k
    omega

lemma mem_genSet_iff (n v : ℕ) : v ∈ genSet n ↔ 2 ^ n ≤ v + 1 ∧ v + 1 < 2 ^ (n + 1) := by
  rw [mem_genSet, gen_eq_iff]

lemma gen_of_mem_genSet {n k : ℕ} (hk : k ∈ genSet n) : gen k = n := (mem_genSet k n).1 hk

/-! ## The two subtrees of the root -/

lemma subIx_zero (w : ℕ) : subIx w 0 = w + 1 := by
  simp [subIx, gen_zero]

lemma subIx_ne_zero (w j : ℕ) : subIx w j ≠ 0 := by
  unfold subIx
  have : 0 < (w + 1) * 2 ^ gen j := by positivity
  omega

lemma gen_subIx (w j : ℕ) (hw : w < 2) : gen (subIx w j) = gen j + 1 := by
  have hb := gen_bounds j
  have h1 : 2 ^ (gen j + 1) = 2 * 2 ^ gen j := by rw [pow_succ]; ring
  have h2 : 2 ^ (gen j + 1 + 1) = 2 * 2 ^ (gen j + 1) := by rw [pow_succ]; ring
  unfold subIx
  interval_cases w <;> exact gen_eq _ _ (by omega) (by omega)

lemma subIx_child (w p c : ℕ) (hc : c < 2) :
    subIx w (2 * p + 1 + c) = 2 * subIx w p + 1 + c := by
  unfold subIx
  rw [gen_child p c hc, pow_succ]
  ring

lemma subIx_inj (w : ℕ) (hw : w < 2) : Function.Injective (subIx w) := by
  intro a b h
  have hg : gen a = gen b := by
    have := congrArg gen h
    rw [gen_subIx w a hw, gen_subIx w b hw] at this
    omega
  unfold subIx at h
  rw [hg] at h
  omega

lemma subIx_ne (j j' : ℕ) : subIx 0 j ≠ subIx 1 j' := by
  intro h
  have hg : gen j = gen j' := by
    have := congrArg gen h
    rw [gen_subIx 0 j (by omega), gen_subIx 1 j' (by omega)] at this
    omega
  have hb := gen_bounds j
  have hb' := gen_bounds j'
  have h1 : 2 ^ (gen j' + 1) = 2 * 2 ^ gen j' := by rw [pow_succ]; ring
  unfold subIx at h
  rw [hg] at h hb
  omega

lemma subIx_lt_iff (w i h : ℕ) (hw : w < 2) : subIx w i < 2 ^ (h + 1) - 1 ↔ i < 2 ^ h - 1 := by
  rw [gen_lt_iff, gen_lt_iff, gen_subIx w i hw]
  omega

/-- A vertex of the heap is the root or lies in one of the two subtrees. -/
def splitFun : Unit ⊕ (ℕ ⊕ ℕ) → ℕ :=
  Sum.elim (fun _ => 0) (Sum.elim (subIx 0) (subIx 1))

lemma splitFun_surjective : Function.Surjective splitFun := by
  intro k
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact ⟨Sum.inl (), rfl⟩
  have hb := gen_bounds k
  obtain ⟨n, hn⟩ : ∃ n, gen k = n + 1 := by
    refine Nat.exists_eq_add_one.2 (Nat.pos_of_ne_zero fun h0 => ?_)
    rw [h0] at hb
    norm_num at hb
    omega
  rw [hn] at hb
  have h1 : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have h2 : 2 ^ (n + 1 + 1) = 2 * 2 ^ (n + 1) := by rw [pow_succ]; ring
  rcases lt_or_ge (k + 1) (3 * 2 ^ n) with h | h
  · refine ⟨Sum.inr (Sum.inl (k - 2 ^ n)), ?_⟩
    have hg : gen (k - 2 ^ n) = n := gen_eq _ _ (by omega) (by omega)
    simp only [splitFun, Sum.elim_inr, Sum.elim_inl, subIx, hg]
    omega
  · refine ⟨Sum.inr (Sum.inr (k - 2 * 2 ^ n)), ?_⟩
    have hg : gen (k - 2 * 2 ^ n) = n := gen_eq _ _ (by omega) (by omega)
    simp only [splitFun, Sum.elim_inr, subIx, hg]
    omega

lemma genSet_succ (n : ℕ) :
    genSet (n + 1) = (genSet n).image (subIx 0) ∪ (genSet n).image (subIx 1) := by
  ext k
  simp only [Finset.mem_union, Finset.mem_image, mem_genSet]
  constructor
  · intro hk
    obtain ⟨(_ | j | j), rfl⟩ := splitFun_surjective k
    · simp only [splitFun, Sum.elim_inl] at hk
      rw [gen_eq 0 0 (by norm_num) (by norm_num)] at hk
      omega
    · simp only [splitFun, Sum.elim_inr, Sum.elim_inl] at hk ⊢
      rw [gen_subIx 0 j (by omega)] at hk
      exact Or.inl ⟨j, by omega, rfl⟩
    · simp only [splitFun, Sum.elim_inr] at hk ⊢
      rw [gen_subIx 1 j (by omega)] at hk
      exact Or.inr ⟨j, by omega, rfl⟩
  · rintro (⟨j, hj, rfl⟩ | ⟨j, hj, rfl⟩)
    · rw [gen_subIx 0 j (by omega), hj]
    · rw [gen_subIx 1 j (by omega), hj]

/-! ## The subtree of a vertex -/

/-- The vertex of the subtree of `v` which has the number `i`. -/
def sub (v i : ℕ) : ℕ := i + v * 2 ^ gen i

lemma sub_zero (v : ℕ) : sub v 0 = v := by simp [sub, gen_zero]

lemma sub_child (v i : ℕ) {c : ℕ} (hc : c < 2) :
    sub v (2 * i + 1 + c) = 2 * sub v i + 1 + c := by
  unfold sub
  rw [gen_child _ _ hc, pow_succ]
  ring

lemma sub_ne_zero (v : ℕ) {i : ℕ} (hi : i ≠ 0) : sub v i ≠ 0 := by
  unfold sub; omega

lemma sub_strictMono (v : ℕ) : StrictMono (sub v) := fun _ _ hij =>
  add_lt_add_of_lt_of_le hij
    (Nat.mul_le_mul_left v (Nat.pow_le_pow_right two_pos (gen_mono hij.le)))

lemma gen_sub {n v : ℕ} (hv : gen v = n) (i : ℕ) : gen (sub v i) = n + gen i := by
  have h1 := gen_bounds v
  have h2 := gen_bounds i
  rw [hv] at h1
  have a1 : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have a2 : 2 ^ (gen i + 1) = 2 * 2 ^ gen i := by ring
  rw [a1] at h1; rw [a2] at h2
  refine gen_eq _ _ ?_ ?_
  · rw [pow_add]
    unfold sub
    have : 2 ^ n * 2 ^ gen i ≤ (v + 1) * 2 ^ gen i := Nat.mul_le_mul_right _ h1.1
    rw [add_mul, one_mul] at this
    omega
  · have a3 : 2 ^ (n + gen i + 1) = 2 * 2 ^ n * 2 ^ gen i := by ring
    rw [a3]
    unfold sub
    have : (v + 2) * 2 ^ gen i ≤ (2 * 2 ^ n) * 2 ^ gen i := Nat.mul_le_mul_right _ (by omega)
    rw [add_mul] at this
    omega

lemma parent_sub (v : ℕ) {i : ℕ} (hi : i ≠ 0) : parent (sub v i) = sub v (parent i) := by
  conv_lhs => rw [eq_child hi]
  rw [sub_child v _ (childNo_lt i), parent_child (childNo_lt i)]

lemma childNo_sub (v : ℕ) {i : ℕ} (hi : i ≠ 0) : childNo (sub v i) = childNo i := by
  conv_lhs => rw [eq_child hi]
  rw [sub_child v _ (childNo_lt i), childNo_child (childNo_lt i)]

lemma iterate_parent_sub (v : ℕ) : ∀ t i : ℕ, t ≤ gen i →
    parent^[t] (sub v i) = sub v (parent^[t] i) ∧ gen (parent^[t] i) + t = gen i := by
  intro t
  induction t with
  | zero => intro i _; exact ⟨rfl, rfl⟩
  | succ t ih =>
    intro i hi
    have hi0 : i ≠ 0 := by
      rintro rfl; rw [gen_zero] at hi; omega
    have hg := gen_parent_add_one hi0
    have := ih (parent i) (by omega)
    refine ⟨?_, ?_⟩
    · rw [Function.iterate_succ_apply, Function.iterate_succ_apply, parent_sub v hi0]
      exact this.1
    · rw [Function.iterate_succ_apply]; omega

lemma sub_subIx (v w i : ℕ) (hw : w < 2) : sub v (subIx w i) = sub (2 * v + 1 + w) i := by
  unfold sub
  rw [gen_subIx w i hw, pow_succ]
  unfold subIx
  ring

lemma sub_inj {n v v' i i' : ℕ} (hv : gen v = n) (hv' : gen v' = n)
    (h : sub v i = sub v' i') : v = v' := by
  have hg : gen i = gen i' := by
    have h1 := gen_sub hv i
    have h2 := gen_sub hv' i'
    rw [h] at h1; omega
  have h1 := (iterate_parent_sub v (gen i) i le_rfl).1
  have h2 := (iterate_parent_sub v' (gen i') i' le_rfl).1
  rw [iterate_parent_gen, sub_zero] at h1 h2
  rw [h, hg, h2] at h1
  exact h1.symm

/-- The generation `j + m` consists of the generations `m` of the subtrees of the generation `j`. -/
lemma sum_genSet_add {M : Type*} [AddCommMonoid M] (j m : ℕ) (f : ℕ → M) :
    ∑ u ∈ genSet (j + m), f u = ∑ v ∈ genSet j, ∑ i ∈ genSet m, f (sub v i) := by
  have hsize : ∀ n, (genSet n).card = 2 ^ n := by
    intro n
    have : 0 < 2 ^ n := Nat.two_pow_pos n
    rw [genSet, Nat.card_Ico, pow_succ]
    omega
  have hmem : ∀ x ∈ genSet j ×ˢ genSet m, sub x.1 x.2 ∈ genSet (j + m) := by
    rintro ⟨v, i⟩ hx
    obtain ⟨hv, hi⟩ := Finset.mem_product.1 hx
    have hs : sub v i = i + v * 2 ^ m := by rw [sub, gen_of_mem_genSet hi]
    change sub v i ∈ genSet (j + m)
    rw [mem_genSet_iff] at hv hi ⊢
    rw [hs, show j + m + 1 = (j + 1) + m by omega, pow_add 2 j m, pow_add 2 (j + 1) m]
    rw [pow_succ 2 m] at hi
    have h1 : 2 ^ j * 2 ^ m ≤ (v + 1) * 2 ^ m := Nat.mul_le_mul_right _ hv.1
    have h2 : (v + 2) * 2 ^ m ≤ 2 ^ (j + 1) * 2 ^ m := Nat.mul_le_mul_right _ (by omega)
    constructor <;> linarith [hi.1, hi.2]
  have hinj : Set.InjOn (fun x : ℕ × ℕ => sub x.1 x.2) (genSet j ×ˢ genSet m : Finset (ℕ × ℕ)) := by
    rintro ⟨v, i⟩ hx ⟨v', i'⟩ hx' he
    obtain ⟨-, hi⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx)
    obtain ⟨-, hi'⟩ := Finset.mem_product.1 (Finset.mem_coe.1 hx')
    have hb : ∀ k ∈ genSet m, k + 1 - 2 ^ m < 2 ^ m ∧ 2 ^ m ≤ k + 1 := by
      intro k hk
      rw [mem_genSet_iff, pow_succ] at hk
      omega
    have key : ∀ w k, k ∈ genSet m →
        sub w k + 1 - 2 ^ m = (k + 1 - 2 ^ m) + 2 ^ m * w := by
      intro w k hk
      have := (hb k hk).2
      rw [sub, gen_of_mem_genSet hk, Nat.mul_comm w]
      omega
    have e : (i + 1 - 2 ^ m) + 2 ^ m * v = (i' + 1 - 2 ^ m) + 2 ^ m * v' := by
      dsimp only at he
      rw [← key v i hi, ← key v' i' hi', he]
    have hpos : 0 < 2 ^ m := Nat.two_pow_pos m
    have e1 := congrArg (· % 2 ^ m) e
    have e2 := congrArg (· / 2 ^ m) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hb i hi).1,
      Nat.mod_eq_of_lt (hb i' hi').1] at e1
    simp only [Nat.add_mul_div_left _ _ hpos, Nat.div_eq_of_lt (hb i hi).1,
      Nat.div_eq_of_lt (hb i' hi').1, zero_add] at e2
    have h1 := (hb i hi).2
    have h2 := (hb i' hi').2
    exact Prod.ext e2 (by dsimp only; omega)
  have himg : (genSet j ×ˢ genSet m).image (fun x => sub x.1 x.2) = genSet (j + m) := by
    refine Finset.eq_of_subset_of_card_le (Finset.image_subset_iff.2 hmem) ?_
    rw [Finset.card_image_of_injOn hinj, Finset.card_product, hsize, hsize, hsize, pow_add]
  rw [← himg, Finset.sum_image hinj, Finset.sum_product]

lemma sum_genSet_succ {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ∑ u ∈ genSet (n + 1), f u = ∑ v ∈ genSet n, (f (2 * v + 1) + f (2 * v + 2)) := by
  have h1 : genSet 1 = {1, 2} := by decide
  rw [sum_genSet_add n 1]
  refine Finset.sum_congr rfl fun v _ => ?_
  have e1 : sub v 1 = 2 * v + 1 := by
    have := sub_child v 0 (c := 0) two_pos
    rwa [sub_zero] at this
  have e2 : sub v 2 = 2 * v + 2 := by
    have := sub_child v 0 (c := 1) one_lt_two
    rw [sub_zero] at this
    exact this
  rw [h1, Finset.sum_pair (by omega), e1, e2]

/-! ## Lying in the subtree of a vertex -/

lemma below_self (k : ℕ) : Below k k := ⟨le_rfl, by simp⟩

lemma below_zero (j : ℕ) : Below 0 j :=
  ⟨by rw [gen_zero]; omega, by rw [gen_zero, Nat.sub_zero, iterate_parent_gen]⟩

lemma below_le {i k : ℕ} (h : Below i k) : i ≤ k := h.2 ▸ iterate_parent_le _ _

lemma below_trans {u v t : ℕ} (h1 : Below u v) (h2 : Below v t) : Below u t := by
  refine ⟨le_trans h1.1 h2.1, ?_⟩
  have e : gen t - gen u = (gen v - gen u) + (gen t - gen v) := by
    have := h1.1
    have := h2.1
    omega
  rw [e, Function.iterate_add_apply, h2.2, h1.2]

lemma below_parent {c k : ℕ} (h : Below c k) (hc : c ≠ 0) : Below (parent c) k := by
  have hg := gen_parent_add_one hc
  have h1 := h.1
  refine ⟨by omega, ?_⟩
  rw [show gen k - gen (parent c) = (gen k - gen c) + 1 by omega,
    Function.iterate_succ_apply', h.2]

lemma below_child {j k : ℕ} (hk : k ≠ 0) (h : Below j (parent k)) : Below j k := by
  have hg := gen_parent_add_one hk
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, ?_⟩
  have e : gen k - gen j = (gen (parent k) - gen j) + 1 := by omega
  rw [e, Function.iterate_succ_apply]
  exact h2

lemma below_iterate {a j s : ℕ} (hB : Below a j) (hs : s ≤ gen a) : Below (parent^[s] a) j := by
  obtain ⟨h1, h2⟩ := hB
  refine ⟨by rw [gen_iterate]; omega, ?_⟩
  rw [gen_iterate, show gen j - (gen a - s) = s + (gen j - gen a) by omega,
    Function.iterate_add_apply, h2]

lemma below_sub {n v : ℕ} (hv : gen v = n) (i : ℕ) : Below v (sub v i) := by
  have hg := gen_sub hv i
  refine ⟨by omega, ?_⟩
  have : gen (sub v i) - gen v = gen i := by omega
  rw [this, (iterate_parent_sub v _ i le_rfl).1, iterate_parent_gen, sub_zero]

lemma top_coe (h m : ℕ) : top (h : ℕ∞) m = parent^[min h (gen m)] m := by
  unfold top
  rw [← Nat.mono_cast.map_min, ENat.toNat_natCast]

lemma top_top (k : ℕ) : top ⊤ k = 0 := by
  unfold top
  rw [min_eq_right le_top, ENat.toNat_natCast, iterate_parent_gen]

lemma below_top (k j : ℕ) : Below (top ⊤ k) j := by
  rw [top_top]
  exact below_zero j

/-- Within the first `h` generations the consulted subtree is the whole tree. -/
lemma below_top_of_gen_le {h v : ℕ} (hv : gen v ≤ h) (v' : ℕ) : Below (top (h : ℕ∞) v) v' := by
  rw [top_coe, min_eq_right hv, iterate_parent_gen]
  exact below_zero v'

lemma top_sub {n v h k : ℕ} (hv : gen v = n) (hk : gen k = h) : top (h : ℕ∞) (sub v k) = v := by
  rw [top_coe, gen_sub hv, hk, min_eq_left (by omega), ← hk,
    (iterate_parent_sub v _ k le_rfl).1, iterate_parent_gen, sub_zero]

/-! ## Dependence on the marks -/

lemma pos_congr {ω ω' : Marks d} :
    ∀ k : ℕ, (∀ j ≤ k, ω j = ω' j) → pos ω k = pos ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    match k with
    | 0 => simp [pos]
    | k + 1 =>
      have hp : parent (k + 1) < k + 1 := by unfold parent; omega
      rw [pos, pos, hk (k + 1) le_rfl, ih _ hp fun j hj => hk j (le_trans hj hp.le)]

lemma data_congr (seed : Bool) (h : ℕ∞) {ω ω' : Marks d} :
    ∀ k : ℕ, (∀ j ≤ k, ω j = ω' j) → data seed h ω k = data seed h ω' k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk
    have hprior : (((Finset.range k).attach.filter fun j =>
          (data seed h ω j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω j.1 = pos ω k).map
          ⟨Subtype.val, Subtype.val_injective⟩) =
        (((Finset.range k).attach.filter fun j =>
          (data seed h ω' j.1).1 = true ∧ Below (top h k) j.1 ∧ pos ω' j.1 = pos ω' k).map
          ⟨Subtype.val, Subtype.val_injective⟩) := by
      congr 1
      refine Finset.filter_congr fun j _ => ?_
      have hj : j.1 < k := Finset.mem_range.1 j.2
      have hjk : ∀ i ≤ j.1, ω i = ω' i := fun i hi => hk i (le_trans hi hj.le)
      rw [ih j.1 hj hjk, pos_congr j.1 hjk, pos_congr k hk]
    have hmax : ∀ (s : Finset ℕ), (∀ j ∈ s, j < k) → ∀ hs : s.Nonempty,
        ω (s.max' hs) = ω' (s.max' hs) :=
      fun s hs hne => hk _ (hs _ (s.max'_mem hne)).le
    rw [data.eq_1 seed h ω k, data.eq_1 seed h ω' k]
    simp only []
    rw [← hprior]
    refine Prod.ext ?_ ?_
    · dsimp only
      split
      · rfl
      · rename_i hk0
        have hp : parent k < k := by unfold parent; omega
        rw [ih _ hp fun j hj => hk j (le_trans hj hp.le), hk k le_rfl, hk _ hp.le]
    · dsimp only
      split
      · rename_i hne
        rw [hmax _ (fun j hj => ?_) hne]
        obtain ⟨a, _, rfl⟩ := Finset.mem_map.1 hj
        exact Finset.mem_range.1 a.2
      · rw [hk k le_rfl]

lemma alive_congr (seed : Bool) (h : ℕ∞) (k : ℕ) {ω ω' : Marks d} (hω : ∀ v ≤ k, ω v = ω' v) :
    Alive seed h ω k ↔ Alive seed h ω' k := by
  unfold Alive
  rw [data_congr seed h k hω]

/-! ## Which vertices exist -/

lemma alive_zero (seed : Bool) (h : ℕ∞) (ω : Marks d) : Alive seed h ω 0 := by
  unfold Alive
  rw [data]
  simp

lemma alive_iff (seed : Bool) (h : ℕ∞) (ω : Marks d) {k : ℕ} (hk : k ≠ 0) :
    Alive seed h ω k ↔ Alive seed h ω (parent k) ∧ (ω k).2.2.2 = true ∧
      childNo k + (ω (parent k)).2.1.toNat < 1 + (data seed h ω (parent k)).2.toNat := by
  unfold Alive
  conv_lhs => rw [data]
  simp [hk, and_assoc]

lemma alive_parent (seed : Bool) (h : ℕ∞) (ω : Marks d) (k : ℕ)
    (ha : Alive seed h ω k) : Alive seed h ω (parent k) := by
  by_cases hk : k = 0
  · subst hk
    exact ha
  exact ((alive_iff seed h ω hk).1 ha).1

lemma alive_parent_iterate (seed : Bool) (h : ℕ∞) (ω : Marks d) (m k : ℕ)
    (ha : Alive seed h ω k) : Alive seed h ω (parent^[m] k) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact alive_parent seed h ω _ ih

lemma alive_child {seed : Bool} {h : ℕ∞} {ω : Marks d} (hret : ∀ k, (ω k).2.2.2 = true)
    (p c : ℕ) (hc : c < 2) :
    Alive seed h ω (2 * p + 1 + c) ↔ Alive seed h ω p ∧ c < emitted seed h ω p := by
  rw [alive_iff seed h ω (show 2 * p + 1 + c ≠ 0 by omega), parent_child hc, childNo_child hc]
  unfold emitted
  refine and_congr_right fun _ => ?_
  have := Bool.toNat_le (ω p).2.1
  simp only [hret, true_and]
  omega

lemma alive_below {seed : Bool} {h : ℕ∞} {ω : Marks d} {i k : ℕ}
    (hk : Alive seed h ω k) (hb : Below i k) : Alive seed h ω i := by
  have := alive_parent_iterate seed h ω (gen k - gen i) k hk
  rwa [hb.2] at this

lemma alive_of_sub {seed : Bool} {h : ℕ∞} {ω : Marks d} (v i : ℕ)
    (ha : Alive seed h ω (sub v i)) : Alive seed h ω v := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    by_cases hi : i = 0
    · rwa [hi, sub_zero] at ha
    have e : parent (sub v i) = sub v (parent i) := parent_sub v hi
    have := alive_parent seed h ω _ ha
    rw [e] at this
    exact ih (parent i) (parent_lt hi) this

lemma retained_of_alive (seed : Bool) (h : ℕ∞) (ω : Marks d) :
    ∀ k, Alive seed h ω k → Retained ω k := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro hk m hm
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · have : ∀ m, parent^[m] 0 = 0 := fun m =>
        Function.iterate_fixed (show parent 0 = 0 from rfl) m
      exact absurd (this m) hm
    · have hk' := (alive_iff seed h ω hk0.ne').1 hk
      rcases m with _ | m
      · exact hk'.2.1
      · rw [Function.iterate_succ_apply] at hm ⊢
        exact ih (parent k) (parent_lt hk0.ne') hk'.1 m hm

end ArwHighDim.Seeded.Index
