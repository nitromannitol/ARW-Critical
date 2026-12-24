/- The killed Green function `gkill` is symmetric, vanishes when its second argument lies outside the
set, and solves the Poisson equation with a point source of mass `2d` inside the set. -/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-- Row 21: the killed Green function of a finite set is symmetric, vanishes when the second point
lies outside the set, and the lattice Laplacian of `gkill d A x` equals minus `2d` times the point
mass at `x` at every point of the set. All three follow from the corresponding facts for the
library's killed Green function, multiplied by `2d`. -/
theorem row21_holds : Row21 := by
  intro d hd A hA
  have hd1 : 1 ≤ d := by omega
  refine ⟨fun x y => ?_, fun x y hy => ?_, fun x _ y hy => ?_⟩
  · simp only [gkill]
    rw [KilledGreen.killedGreen_symm hd1 A x y]
  · simp only [gkill]
    rw [KilledGreen.killedGreen_symm hd1 A x y, KilledGreen.killedGreen_of_not_mem A y x hy]
    simp
  · show (zd d).laplacian (fun z => 2 * (d : ℝ) * (zdKilledGreen d A x z).toReal) y = _
    rw [KilledGreen.laplacian_const_mul, KilledGreen.killedGreen_poisson hd1 A hA x y hy]
    split_ifs <;> ring

end LaplacianGrowth.PeriodicBall
