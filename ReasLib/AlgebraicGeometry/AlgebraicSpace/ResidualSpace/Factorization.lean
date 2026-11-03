/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ResidualSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale.FiniteAbove
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Decent

/-!
# Factorization through residual spaces at quasi-compact field-valued points

A morphism from a reduced algebraic space whose image on points is a singleton
`{x}` factors through a residual space at `x` when `x` is represented by a
quasi-compact monomorphism from the spectrum of a field.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsResidualSpace

end IsResidualSpace

namespace FieldValuedPoint

end FieldValuedPoint

end AlgebraicGeometry.AlgebraicSpace
