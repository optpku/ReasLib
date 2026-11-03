/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.MeromorphicSection.ClassGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Picard

/-!
# Picard comparison with the Weil divisor class group

On a locally Noetherian integral algebraic space, the Weil divisor class of an
invertible module induces a canonical additive homomorphism from the Picard group
to the Weil divisor class group. Extending this comparison to arbitrary ringed
sites requires appropriate divisor theory.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace
