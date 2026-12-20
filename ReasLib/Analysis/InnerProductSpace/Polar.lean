/-
Copyright (c) 2026 the contributors to this file. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: ReasBook Team
Project credit: https://github.com/optpku/ReasBook
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Analysis.InnerProductSpace.Orthogonal
public import Mathlib.Analysis.LocallyConvex.Polar

/-!
# Polar submodules and orthogonal complements

For the real inner-product bilinear form, a vector belongs to the polar
submodule of `L` exactly when it pairs to zero with every vector in `L`.
Thus this polar submodule equals the orthogonal complement of `L`.

## References

* Michele Conforti, Gérard Cornuéjols, and Giacomo Zambelli, *Integer Programming*, Section 3.16.
-/

public section

namespace Submodule

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A vector belongs to the polar submodule for the real inner-product bilinear form exactly
when its inner product with every vector of the submodule vanishes. -/
theorem mem_polarSubmodule_inner_iff (L : Submodule ℝ E) (x : E) :
    x ∈ LinearMap.polarSubmodule (innerₗ E) L ↔ ∀ y ∈ L, inner ℝ y x = 0 := by
  change x ∈ (innerₗ E).polar L ↔ ∀ y ∈ L, inner ℝ y x = 0
  rw [LinearMap.polar_subMulAction]
  simp

/-- The orthogonal complement of a real submodule equals its polar submodule for the
inner-product bilinear form. -/
theorem orthogonal_eq_polarSubmodule_inner (L : Submodule ℝ E) :
    Lᗮ = LinearMap.polarSubmodule (innerₗ E) L := by
  ext x
  rw [Submodule.mem_orthogonal, L.mem_polarSubmodule_inner_iff]

end Submodule
