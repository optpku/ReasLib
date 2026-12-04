/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dual.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.OpenImmersion.BasicOpen
public import ReasLib.LinearAlgebra.TensorProduct.RightModule
public import ReasLib.RingTheory.QuasiFinite.FiniteType

/-!
# Relative dualizing modules

This module gathers prerequisites for relative duality over commutative algebras.
It exports linear duals and tensor products, including the scoped module action
of the right tensor factor. It also exports results on basic affine opens of an
open immersion and the finite-type quasi-finiteness condition, which give
algebraic and geometric tools for working locally.
-/

@[expose] public section

open AlgebraicGeometry
open scoped TensorProduct TensorProduct.Right

universe u v w

namespace Algebra

namespace DualModule

end DualModule

-- The scoped registration is opt-in because this dual action competes with other module descriptions.

open scoped Algebra.DualModule

namespace DualModule

end DualModule

namespace RelativeDualizingModule

end RelativeDualizingModule

end Algebra
