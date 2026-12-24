/-
The inductive step: a trial of a box of level `n + 1` is carried out by legal topplings in its box.
The entrance of a box which is tried for the first time holds a particle and has not been toppled.
-/
import LongRange.ShortPieces

open ArwMonotonicity ArwDensity

namespace ArwLongrange
namespace Short
namespace RunUpProof

variable {d : ℕ} {sc : Scale} {ξ : Marks d} {N n : ℕ}

private abbrev Q (d : ℕ) := List (Site d × ℕ)

private abbrev T (d : ℕ) := List (Site d) × List (List (Site d × ℕ))

private lemma box_up {x y : Site d} (h : boxAt d sc n x = boxAt d sc n y) :
    boxAt d sc (n + 1) x = boxAt d sc (n + 1) y := by
  simp only [boxAt, h]

/-- A jump of a list given by a trial of level `n`, after it has been made. -/
private def Jump (sc : Scale) (ξ : Marks d) (n : ℕ) (q : Site d × ℕ) (l' : List (Site d)) : Prop :=
  q.2 < l'.count q.1 ∧ sigma ξ q.1 q.2 = false ∧
    ∀ i, 1 ≤ i → i ≤ n → cat ξ i q = 1 ∧ offset d sc i q.1 ∈ wBox d sc i

private lemma Jump.append {q : Site d × ℕ} {l' : List (Site d)} (h : Jump sc ξ n q l')
    (m : List (Site d)) : Jump sc ξ n q (l' ++ m) :=
  ⟨h.1.trans_le (by rw [List.count_append]; exact Nat.le_add_right _ _), h.2⟩

/-- What holds between the tried boxes, the lists and the topplings `l'` added after `l`. -/
private structure Inv (sc : Scale) (ξ : Marks d) (N n : ℕ) (e : Site d) (l : List (Site d))
    (t : T d) (D : List (Q d)) (l' : List (Site d)) : Prop where
  legal : Legal (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l')
  boxes : ∀ x ∈ l', boxAt d sc n x ∈ t.1
  root : boxAt d sc n e ∈ t.1
  made : ∀ L ∈ D ++ t.2, ∀ q ∈ L, Jump sc ξ n q l'
  card : 0 < sc.K → D.length + t.2.length ≤ (l'.map (boxAt d sc n)).toFinset.card

private lemma tried_sub (child : Site d → Option (Q d)) (t : T d) (q : Site d × ℕ) :
    t.1 ⊆ (useJump sc ξ n child t q).1 := by
  unfold useJump
  split_ifs
  · dsimp only
    split_ifs
    · exact List.Subset.refl _
    · exact List.subset_cons_self _ _
  · exact List.Subset.refl _

private lemma fold_sub (child : Site d → Option (Q d)) (qs : Q d) (t : T d) :
    t.1 ⊆ (qs.foldl (useJump sc ξ n child) t).1 := by
  induction qs generalizing t with
  | nil => exact List.Subset.refl _
  | cons q qs ih => exact List.Subset.trans (tried_sub child t q) (ih _)

private lemma step_sub (child : Site d → Option (Q d)) (s : StateUp d) :
    s.tried ⊆ (stepUp sc ξ n child s).tried := by
  unfold stepUp
  split_ifs
  · split
    · exact List.Subset.refl _
    · exact fold_sub child _ (_, _)
  · exact List.Subset.refl _

private lemma iter_sub (child : Site d → Option (Q d)) (s : StateUp d) {a b : ℕ} (h : a ≤ b) :
    ((stepUp sc ξ n child)^[a] s).tried ⊆ ((stepUp sc ξ n child)^[b] s).tried := by
  induction b, h using Nat.le_induction with
  | base => exact List.Subset.refl _
  | succ b _ ih =>
    rw [Function.iterate_succ_apply']
    exact List.Subset.trans ih (step_sub child _)

private lemma one_le_card {l' : List (Site d)} {j k : ℕ}
    (h : kn sc k ≤ (l'.map (boxAt d sc j)).toFinset.card) (hK : 0 < sc.K) : ∃ x, x ∈ l' := by
  have hpos : 0 < kn sc k := Nat.mul_pos (Nat.two_pow_pos _) hK
  obtain ⟨y, hy⟩ := Finset.card_pos.1 (hpos.trans_le h)
  obtain ⟨x, hx, -⟩ := List.mem_map.1 (List.mem_toFinset.1 hy)
  exact ⟨x, hx⟩

/-- What is assumed in one inductive step. -/
private structure Ctx (sc : Scale) (ξ : Marks d) (N n : ℕ) (e : Site d) (l : List (Site d))
    (F : List (Site d)) : Prop where
  land : LandPiece
  entr : EntrancePiece
  hit : HitPiece
  good : Good d sc ξ
  le : n + 1 ≤ N
  loc : LocalClaim d sc n
  run : RunClaim d sc N n
  zero : boxAt d sc (n + 1) 0 = boxAt d sc (n + 1) e → e = 0
  fresh : ∀ x, boxAt d sc (n + 1) x = boxAt d sc (n + 1) e → l.count x = 0
  conf : ∀ I ∈ F, ∀ y, boxAt d sc n y = I → boxAt d sc (n + 1) y = boxAt d sc (n + 1) e

private lemma use_inv {e : Site d} {l F : List (Site d)} (c : Ctx sc ξ N n e l F)
    {t : T d} {D : List (Q d)} {l' : List (Site d)} (hi : Inv sc ξ N n e l t D l')
    {q : Site d × ℕ} (hq : Jump sc ξ n q l')
    (hF : (useJump sc ξ n (trial d sc ξ n) t q).1 ⊆ F) :
    ∃ m, Inv sc ξ N n e l (useJump sc ξ n (trial d sc ξ n) t q) D (l' ++ m) := by
  have same : ∃ m, Inv sc ξ N n e l t D (l' ++ m) := ⟨[], by rwa [List.append_nil]⟩
  by_cases hcat : cat ξ (n + 1) q = 0
  swap
  · have h : useJump sc ξ n (trial d sc ξ n) t q = t := by
      unfold useJump
      rw [ite_eq_right hcat]
    rwa [h]
  set I := boxAt d sc n q.1 + vv ξ (n + 1) q with hI
  by_cases hmem : I ∈ t.1
  · have h : useJump sc ξ n (trial d sc ξ n) t q = t := by
      unfold useJump
      rw [ite_eq_left hcat]
      exact ite_eq_left hmem
    rwa [h]
  set y := entrance d sc ξ q n I with hy
  have h : useJump sc ξ n (trial d sc ξ n) t q =
      (I :: t.1, t.2 ++ (trial d sc ξ n y).toList) := by
    unfold useJump
    rw [ite_eq_left hcat]
    exact ite_eq_right hmem
  rw [h] at hF ⊢
  have hzz : ∀ i, 1 ≤ i → zz ξ i q ∈ zBox d sc i := fun i hi1 =>
    (((c.good q.1).2 q.2).2 i hi1).1
  obtain ⟨hb, ho⟩ := c.land d sc ξ N q (n + 1) (Nat.succ_le_succ (Nat.zero_le _)) c.le
    (fun i h1 h2 => hq.2.2 i h1 (by omega)) hcat (fun i h1 _ => hzz i h1)
  have htar : q.1 + jumpVec d sc ξ N q = y :=
    (c.entr d sc ξ q n I).2 _ hb fun i h1 h2 => ho i h1 (by omega)
  obtain ⟨hyb, hyo⟩ := (c.entr d sc ξ q n I).1 fun i h1 _ => hzz i h1
  have hyup : boxAt d sc (n + 1) y = boxAt d sc (n + 1) e :=
    c.conf I (hF List.mem_cons_self) y hyb
  have hunt : ∀ x, boxAt d sc n x = I → (l ++ l').count x = 0 := by
    intro x hx
    rw [List.count_append, c.fresh x ((box_up (hx.trans hyb.symm)).trans hyup),
      List.count_eq_zero.2 fun h => hmem (hx ▸ hi.boxes x h)]
  have hact : 0 < actives ((run (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l')).1 y) := by
    have := c.hit d (seedInit ξ.1) (envOf d sc N ξ).2 (l ++ l') q.1 (jumpVec d sc ξ N q) q.2
      (hq.1.trans_le (by rw [List.count_append]; exact Nat.le_add_left _ _))
      (by simp [envOf, hq.2.1])
      ((((c.good q.1).2 q.2).1) N)
      (by rw [htar]; exact hunt y hyb)
    rwa [htar] at this
  have hcent : Central d sc n y := fun i h1 h2 => by
    rw [hyo i h1 h2]
    exact hzz i h1
  have hzero : boxAt d sc n 0 = boxAt d sc n y → y = 0 := by
    intro h0
    have he : e = 0 := c.zero ((box_up h0).trans hyup)
    refine absurd ?_ hmem
    rw [← hyb, ← h0, ← he]
    exact hi.root
  cases htr : trial d sc ξ n y with
  | none =>
    refine ⟨[], ?_⟩
    rw [List.append_nil, Option.toList_none, List.append_nil]
    exact ⟨hi.legal, fun x hx => List.mem_cons_of_mem _ (hi.boxes x hx),
      List.mem_cons_of_mem _ hi.root, hi.made, hi.card⟩
  | some L =>
    obtain ⟨m, hleg, hbox, hout⟩ := c.run ξ c.good y hcent hzero (l ++ l') hi.legal hact
      (fun x hx => hunt x (hx.trans hyb))
    obtain ⟨hmade, hcard⟩ := hout L htr
    have hprop := ((c.loc y hcent ξ c.good).2 L htr).2.2
    have hmI : ∀ x ∈ m, boxAt d sc n x = I := fun x hx => (hbox x hx).trans hyb
    refine ⟨m, ⟨by rwa [← List.append_assoc], ?_, List.mem_cons_of_mem _ hi.root, ?_, ?_⟩⟩
    · intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact List.mem_cons_of_mem _ (hi.boxes x h)
      · rw [hmI x h]
        exact List.mem_cons_self
    · intro L' hL' p hp
      rw [Option.toList_some, ← List.append_assoc] at hL'
      rcases List.mem_append.1 hL' with h | h
      · exact (hi.made L' h p hp).append m
      · rw [List.mem_singleton.1 h] at hp
        refine ⟨(hmade p hp).trans_le ?_, (hprop p hp).1, (hprop p hp).2.2⟩
        rw [List.count_append]
        exact Nat.le_add_left _ _
    · intro hK
      have hold := hi.card hK
      obtain ⟨x, hx⟩ := one_le_card hcard hK
      have hnew : I ∉ (l'.map (boxAt d sc n)).toFinset := by
        intro h
        obtain ⟨z, hz, hzI⟩ := List.mem_map.1 (List.mem_toFinset.1 h)
        exact hmem (hzI ▸ hi.boxes z hz)
      have hsub : insert I (l'.map (boxAt d sc n)).toFinset ⊆
          ((l' ++ m).map (boxAt d sc n)).toFinset := by
        intro J hJ
        rw [List.map_append, List.toFinset_append, Finset.mem_union]
        rcases Finset.mem_insert.1 hJ with rfl | hJ
        · exact Or.inr (List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, hmI x hx⟩))
        · exact Or.inl hJ
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hnew] at h2
      simp only [Option.toList_some, List.length_append, List.length_singleton]
      omega

private lemma fold_inv {e : Site d} {l F : List (Site d)} (c : Ctx sc ξ N n e l F)
    {D : List (Q d)} (qs : Q d) :
    ∀ (t : T d) (l' : List (Site d)), Inv sc ξ N n e l t D l' → (∀ q ∈ qs, Jump sc ξ n q l') →
      (qs.foldl (useJump sc ξ n (trial d sc ξ n)) t).1 ⊆ F →
      ∃ m, Inv sc ξ N n e l (qs.foldl (useJump sc ξ n (trial d sc ξ n)) t) D (l' ++ m) := by
  induction qs with
  | nil => exact fun t l' hi _ _ => ⟨[], by rwa [List.append_nil]⟩
  | cons q qs ih =>
    intro t l' hi hq hF
    obtain ⟨m, hm⟩ := use_inv c hi (hq q List.mem_cons_self)
      (List.Subset.trans (fold_sub _ qs _) hF)
    obtain ⟨m', hm'⟩ := ih _ _ hm
      (fun p hp => (hq p (List.mem_cons_of_mem _ hp)).append m) hF
    exact ⟨m ++ m', by rwa [← List.append_assoc]⟩

private lemma step_inv {e : Site d} {l F : List (Site d)} (c : Ctx sc ξ N n e l F)
    {s : StateUp d} {l' : List (Site d)}
    (hi : Inv sc ξ N n e l (s.tried, s.queue) s.done l')
    (hF : (stepUp sc ξ n (trial d sc ξ n) s).tried ⊆ F) :
    ∃ m, Inv sc ξ N n e l ((stepUp sc ξ n (trial d sc ξ n) s).tried,
      (stepUp sc ξ n (trial d sc ξ n) s).queue) (stepUp sc ξ n (trial d sc ξ n) s).done
      (l' ++ m) := by
  have same : ∃ m, Inv sc ξ N n e l (s.tried, s.queue) s.done (l' ++ m) :=
    ⟨[], by rwa [List.append_nil]⟩
  by_cases hK : s.done.length < kn sc (n + 1)
  swap
  · have h : stepUp sc ξ n (trial d sc ξ n) s = s := by
      unfold stepUp
      rw [ite_eq_right hK]
    rwa [h]
  cases hq : s.queue with
  | nil =>
    have h : stepUp sc ξ n (trial d sc ξ n) s = s := by
      unfold stepUp
      rw [ite_eq_left hK, hq]
    rw [hq] at same
    rwa [h, hq]
  | cons L rest =>
    set t := (L.take sc.k).foldl (useJump sc ξ n (trial d sc ξ n)) (s.tried, rest) with ht
    have h : stepUp sc ξ n (trial d sc ξ n) s = ⟨t.1, t.2, s.done ++ [L]⟩ := by
      unfold stepUp
      rw [ite_eq_left hK, hq]
    rw [h] at hF ⊢
    have hmv : ∀ L' ∈ (s.done ++ [L]) ++ rest, L' ∈ s.done ++ s.queue := fun L' h => by
      rw [hq, List.append_cons]
      exact h
    have hi' : Inv sc ξ N n e l (s.tried, rest) (s.done ++ [L]) l' := by
      refine ⟨hi.legal, hi.boxes, hi.root, fun L' h => hi.made L' (hmv L' h), fun hK' => ?_⟩
      have h2 := hi.card hK'
      simp only [hq, List.length_cons, List.length_append, List.length_nil] at h2 ⊢
      omega
    have hL : ∀ q ∈ L.take sc.k, Jump sc ξ n q l' := fun q hq' =>
      hi.made L (by rw [hq]; exact List.mem_append_right _ List.mem_cons_self) q
        (List.mem_of_mem_take hq')
    exact fold_inv c _ _ _ hi' hL hF

end RunUpProof

open RunUpProof in
theorem RunUpPiece_holds : RunUpPiece := by
  intro _ hland hentr hhit hconf d lam c₀ C₀ α hs N n hn hN hloc hrun ξ hg e hc hz l hl hact hno
  set sc := scaleOf d lam c₀ α with hsc
  cases htr : trial d sc ξ n e with
  | none =>
    refine ⟨[], by rwa [List.append_nil], fun x hx => absurd hx (by simp), fun out hout => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : trial d sc ξ (m + 1 + 1) e = none := by
      show (trial d sc ξ (m + 1) e).bind _ = none
      rw [htr]
      rfl
    rw [h] at hout
    cases hout
  | some L₀ =>
    have hce : Central d sc n e := fun i h1 h2 => hc i h1 (by omega)
    obtain ⟨l₀, hleg, hbox, hout₀⟩ := hrun ξ hg e hce (fun h => hz (box_up h)) l hl hact
      (fun x hx => hno x (box_up hx))
    obtain ⟨hmade, hcard⟩ := hout₀ L₀ htr
    have hprop := ((hloc e hce ξ hg).2 L₀ htr).2.2
    set s := runUp sc ξ n (trial d sc ξ n) e L₀ with hsdef
    have hcu := hconf hentr d lam c₀ C₀ α hs n hn hloc e hc ξ hg L₀ htr
    have c : Ctx sc ξ N n e l s.tried :=
      ⟨hland, hentr, hhit, hg, hN, hloc, hrun, hz, hno, fun I hI y hy => (hcu I hI y hy).1⟩
    set t := (L₀.take (rootUse d sc n)).foldl (useJump sc ξ n (trial d sc ξ n))
      ([boxAt d sc n e], []) with ht
    set s0 : StateUp d := ⟨t.1, t.2, [L₀]⟩ with hs0
    have hrunUp : s = (stepUp sc ξ n (trial d sc ξ n))^[kn sc (n + 1)] s0 := rfl
    have hi₀ : Inv sc ξ N n e l ([boxAt d sc n e], []) [L₀] l₀ := by
      refine ⟨hleg, fun x hx => List.mem_singleton.2 (hbox x hx), List.mem_singleton_self _,
        fun L hL q hq => ?_, fun hK => ?_⟩
      · simp only [List.append_nil, List.mem_singleton] at hL
        rw [hL] at hq
        exact ⟨hmade q hq, (hprop q hq).1, (hprop q hq).2.2⟩
      · obtain ⟨x, hx⟩ := one_le_card hcard hK
        exact Finset.card_pos.2
          ⟨_, List.mem_toFinset.2 (List.mem_map.2 ⟨x, hx, rfl⟩)⟩
    have hsub0 : t.1 ⊆ s.tried := by
      rw [hrunUp]
      exact iter_sub _ s0 (Nat.zero_le _)
    obtain ⟨m₀, hi₁⟩ := fold_inv c (L₀.take (rootUse d sc n)) _ _ hi₀
      (fun q hq => by
        have h := List.mem_of_mem_take hq
        exact ⟨hmade q h, (hprop q h).1, (hprop q h).2.2⟩) hsub0
    have hiter : ∀ k ≤ kn sc (n + 1), ∃ l', Inv sc ξ N n e l
        (((stepUp sc ξ n (trial d sc ξ n))^[k] s0).tried,
          ((stepUp sc ξ n (trial d sc ξ n))^[k] s0).queue)
        ((stepUp sc ξ n (trial d sc ξ n))^[k] s0).done l' := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨_, hi₁⟩
      | succ k ih =>
        intro hk
        obtain ⟨l', hl'⟩ := ih (by omega)
        have hsub := iter_sub (sc := sc) (ξ := ξ) (n := n) (trial d sc ξ n) s0 hk
        rw [← hrunUp, Function.iterate_succ_apply'] at hsub
        rw [Function.iterate_succ_apply']
        obtain ⟨m, hm⟩ := step_inv c hl' hsub
        exact ⟨_, hm⟩
    obtain ⟨l', hi⟩ := hiter _ le_rfl
    rw [← hrunUp] at hi
    refine ⟨l', hi.legal, fun x hx => c.conf _ (hi.boxes x hx) x rfl, fun out hout => ?_⟩
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h : trial d sc ξ (m + 1 + 1) e =
        if s.done.length = kn sc (m + 2) ∧ mOut d sc (m + 2) ≤ (longUp sc ξ (m + 1) s).length
        then some ((longUp sc ξ (m + 1) s).take (mOut d sc (m + 2))) else none := by
      show (trial d sc ξ (m + 1) e).bind _ = _
      rw [htr]
      rfl
    rw [h] at hout
    split_ifs at hout with hcond
    obtain rfl := Option.some.inj hout
    refine ⟨fun q hq => ?_, ?_⟩
    · have h1 := List.mem_of_mem_take hq
      unfold longUp at h1
      obtain ⟨L, hL, hqL⟩ := List.mem_flatMap.1 (List.mem_filter.1 h1).1
      exact (hi.made L (List.mem_append_left _ hL) q (List.mem_of_mem_drop hqL)).1
    · show kn sc (m + 2) ≤ (l'.map (boxAt d sc (m + 1))).toFinset.card
      rcases Nat.eq_zero_or_pos sc.K with hK | hK
      · simp [kn, hK]
      · have h2 := hi.card hK
        have h3 := hcond.1
        omega

end Short
end ArwLongrange
