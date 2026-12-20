/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Dimension of the dual annihilator

For a subspace of a finite-dimensional vector space, the linear functionals
that vanish on the subspace form its dual annihilator. The dimension of
the annihilator equals the codimension of the subspace.
-/

public section

/-- In a finite-dimensional vector space, the dimension of a subspace's dual annihilator
is the ambient dimension minus the dimension of the subspace. -/
theorem Submodule.finrank_dualAnnihilator_eq_sub {K E : Type*} [Field K]
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] (W : Submodule K E) :
    Module.finrank K W.dualAnnihilator = Module.finrank K E - Module.finrank K W := by
  rw [← Subspace.finrank_add_finrank_dualAnnihilator_eq W]
  simp
