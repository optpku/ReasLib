/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.ClassGroup
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Divisor.MeromorphicSection.Quotient
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Existence

/-!
# Weil divisor classes of invertible modules

Regular meromorphic sections of an invertible module on a locally Noetherian
integral algebraic space have a common Weil divisor class. Extending this
construction to ringed sites requires corresponding divisor theories.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable [IsLocallyNoetherian X] 

end AlgebraicGeometry.AlgebraicSpace
