/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points.Topology
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Etale
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Surjective

/-!
# Finite fibres of étale morphisms over a point of an algebraic space

A morphism from a scheme to an algebraic space has finite fibre over a point when
the preimage of that point under the induced map of underlying spaces is a finite
set. This module records the existence of an étale scheme covering with finite
fibres over a given point, and the corresponding affine étale test.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace existsEtaleCoverFiniteFibre

end existsEtaleCoverFiniteFibre

namespace forallAffineEtaleFiniteFibre

end forallAffineEtaleFiniteFibre

end AlgebraicGeometry.AlgebraicSpace
