/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.LinearAlgebra.TensorProduct.Map
public import ReasLib.LinearAlgebra.ExteriorAlgebra.Determinant.Basic
public import Mathlib.LinearAlgebra.CliffordAlgebra.Prod
import Mathlib.Tactic.CrossRefAttribute

/-!
# Determinants of binary direct sums

The forward determinant product map is defined for arbitrary modules by the exterior-algebra
direct-sum equivalence and the determinant kernel's universal property.  For finite projective
modules, its comparison with the tensor range provides separate infrastructure for proving that
the map is an isomorphism without using such a proof to define the forward map.
@stack 0FJB
-/

@[expose] public section

noncomputable section

open scoped TensorProduct Module.Determinant

universe u v w

namespace Module.Determinant

variable (R : Type u) [CommRing R]
variable (M : Type v) [AddCommGroup M] [Module R M]
variable (N : Type w) [AddCommGroup N] [Module R N]

/-- The canonical map from the tensor product of determinant submodules into the tensor product
of the ambient exterior algebras. -/
@[stacks 0FJB "tensor map on determinant submodules"]
abbrev tensorMap :
    det[R](M) ⊗[R] det[R](N) →ₗ[R]
      ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N :=
  TensorProduct.mapIncl det[R](M) det[R](N)

/-- The image of the tensor product of determinant submodules in the ambient tensor product. -/
@[stacks 0FJB "tensor range of determinant submodules"]
abbrev tensorRange :
    Submodule R (ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N) :=
  LinearMap.range (tensorMap R M N)

/-- The canonical inclusion of the determinant tensor range into the ambient tensor product. -/
@[stacks 0FJB "determinant tensor range inclusion"]
abbrev tensorRangeι :
    tensorRange R M N →ₗ[R] ExteriorAlgebra R M ⊗[R] ExteriorAlgebra R N :=
  Submodule.subtype (tensorRange R M N)

/-- The canonical surjection from the tensor product of determinant submodules onto its range. -/
@[stacks 0FJB "lift to the determinant tensor range"]
def tensorLift : det[R](M) ⊗[R] det[R](N) →ₗ[R] tensorRange R M N :=
  (tensorMap R M N).codRestrict (tensorRange R M N)
    (LinearMap.mem_range_self (tensorMap R M N))

end Module.Determinant
