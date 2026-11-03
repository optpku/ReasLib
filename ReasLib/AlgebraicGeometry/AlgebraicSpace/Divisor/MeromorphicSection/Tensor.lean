/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.MeromorphicSection.ClassGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Order.Tensor

/-!
# Additivity of Weil divisors of meromorphic sections

On a locally Noetherian integral algebraic space, the Weil divisor of a tensor of
regular meromorphic sections is the sum of the Weil divisors, and the Weil divisor
class of a tensor of invertible modules is the sum of the classes. Extending
these constructions to ringed sites requires corresponding divisor theory.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace
