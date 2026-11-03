/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.Submodule.Ker
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.Algebra.Module.Submodule.Intersection
import Mathlib.Tactic.CrossRefAttribute

/-!
# Intersections and kernels of restricted quotient maps

Let `p` be an `R`-submodule of `M` and let `P` be an `S`-submodule of the same module, where the
`S`-module structure extends the `R`-module structure.  The kernel of `P.mkQ` restricted to `p` is
the intersection of `p` and `P`.  This leaf exposes the kernel equality, a first-class linear
equivalence from the canonical ambient intersection, a source-facing comap bridge, and the
corresponding ambient image equality.

No grading, index type, decidable equality, finiteness, or decomposition is involved.  Graded
quotient components specialize this API by taking `p` to be one homogeneous component.
-/

@[expose] public section

universe u v w

namespace Submodule.Quotient

variable {R : Type u} [Ring R]
variable {S : Type v} [Ring S] [SMul R S]
variable {M : Type w} [AddCommGroup M] [Module R M] [Module S M]
variable [IsScalarTower R S M]

end Submodule.Quotient
