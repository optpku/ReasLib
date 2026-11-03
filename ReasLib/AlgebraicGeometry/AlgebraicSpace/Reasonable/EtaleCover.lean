/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Reasonable
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology

/-!
# Étale coverings of reasonable algebraic spaces

An algebraic space is reasonable exactly when it admits a jointly surjective
family of étale scheme morphisms with individually universally bounded fibres.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsEtaleCoverUniversallyBoundedFibres

end existsEtaleCoverUniversallyBoundedFibres

end AlgebraicGeometry.AlgebraicSpace
