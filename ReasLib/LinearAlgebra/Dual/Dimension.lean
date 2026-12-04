module

public import Mathlib.LinearAlgebra.Dual.Lemmas

public section

/-- In a finite-dimensional vector space, the dimension of a subspace's dual annihilator
is the ambient dimension minus the dimension of the subspace. -/
theorem Submodule.finrank_dualAnnihilator_eq_sub {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] (W : Submodule K E) :
    Module.finrank K W.dualAnnihilator = Module.finrank K E - Module.finrank K W := by
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq W]
  simp
