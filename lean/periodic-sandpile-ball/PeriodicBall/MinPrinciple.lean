/- The minimum principle on `ℤ^d`: a superharmonic function on a finite nonempty set takes, at
every point of the set, a value at least as large as some value on the outer boundary. -/
import PeriodicBall.Root

set_option autoImplicit false

namespace LaplacianGrowth.PeriodicBall

/-- The minimum principle on `ℤ^d`, in the form used by the rows: it is the library's discrete
minimum principle restricted to points of the set itself. -/
theorem row18_holds : Row18 := by
  intro d hd A hA hne f hf x hx
  exact (zd_discreteMP d hd A hA hne f hf).2 x (Or.inl hx)

end LaplacianGrowth.PeriodicBall
