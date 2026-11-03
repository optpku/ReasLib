/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Algebra

/-!
# Canonical commutative-ring adjunction for conormal comparisons

Transport the actual geometric adjunction through internal commutative rings,
then compare its right adjoint with the canonical small-chart direct image.
-/

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
noncomputable section
universe u
namespace AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra
variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra
