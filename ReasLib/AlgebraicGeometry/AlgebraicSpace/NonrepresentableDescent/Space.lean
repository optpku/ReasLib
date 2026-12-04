/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints

/-!
# Algebraic space imports for nonrepresentable descent

This module re-exports the fppf sheaf quotient of the quadratic Galois cover by its étale
equivalence relation, together with the quotient's structure map to the base. It also
re-exports the functor-of-points framework for algebraic spaces over a scheme.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open AlgebraicGeometry.Scheme

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent

variable (k k' : Type u) [Field k] [Field k'] [Algebra k k'] [IsGalois k k']
  (hdeg : Module.finrank k k' = 2)

end AlgebraicGeometry.AlgebraicSpace.NonrepresentableDescent
