/-
The stabilization of a cube of the stochastic sandpile is a tuple with (L1)-(L3): the statement for
activated random walk, applied to the woven lists.
-/
import HighDim.Ident.Pieces

open ArwMonotonicity ArwDensity ArwStacks ArwPoint
open scoped Classical

namespace ArwHighDim

theorem SsmTuple_holds : SsmTuple := by
  intro hw hk d _ hd W hW h a hfin N R M hcap
  obtain ⟨_, harrow, hjumps, hocc⟩ := hw d 1 one_pos
  set ins := weave (fun _ : Site d => false) a with hins
  have hj : ∀ (Q : Finset (Site d)) (h' : Site d → ℕ) x,
      (arwModel d 1).jumps Q h' ins x = sOdoV d Q (h', a) x := fun Q h' x => (hjumps Q h' a x).symm
  have hodo : ∀ x, odoV d W (h, ins) x ≠ ⊤ := by
    intro x htop
    have h1 : (arwModel d 1).jumps W h ins x = ⊤ := ite_eq_left htop
    rw [hj] at h1
    exact hfin x h1
  have K := hk d hd 1 one_pos W hW h ins hodo N R M (fun x hx => by rw [hj]; exact hcap x hx)
  have har : (arwModel d 1).arrow ins = a := by
    funext y k
    exact harrow _ a y k
  have hu : (fun x => ((arwModel d 1).jumps W h ins x).toNat)
      = fun x => (sOdoV d W (h, a) x).toNat := by
    funext x
    rw [hj]
  have hη : (fun x => (arwModel d 1).occ W h ins x) = fun x => (ssmModel d).occ W h a x := by
    funext x
    exact (hocc W h a (fun y _ => hfin y) x).symm
  rw [hu, hη] at K
  refine ⟨K.domain, K.seed, K.vanish, K.cap, fun x hx hxV => ?_, fun Q hQ hQV hQN x hx => ?_⟩
  · have h1 := K.balance x hx hxV
    rw [har] at h1
    exact h1
  · have h1 := K.stab Q hQ hQV hQN
    rw [har] at h1
    refine ⟨(h1 x hx).1.trans (hj _ _ _), (h1 x hx).2.trans (hocc Q _ a (fun y hy => ?_) x).symm⟩
    have h2 := (h1 y hy).1.trans (hj _ _ _)
    change sOdoV d Q (_, a) y ≠ ⊤
    rw [← h2]
    exact ENat.natCast_ne_top _

end ArwHighDim
