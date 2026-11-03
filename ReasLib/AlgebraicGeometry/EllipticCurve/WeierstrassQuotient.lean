/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.EllipticCurve.WeierstrassAction
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Action
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoid.Quotient.Small
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Groupoids
public import ReasLib.CategoryTheory.Fibered.Groupoids.Hom.OneCell

/-!
# The Weierstrass quotient presentation of elliptic curves

The quotient of the discriminant-open Weierstrass scheme by admissible changes
of variables presents the moduli stack of elliptic curves. Its quotient atlas
agrees with the classifying morphism of the universal Weierstrass family.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicSpace
open CartesianMonoidalCategory MonoidalCategory FiberedCategoryOver.Groupoids
open scoped Bicategory CategoryTheory.MonObj

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

end AlgebraicGeometry.AlgebraicStack.WeierstrassQuotient

namespace AlgebraicGeometry.EllipticCurve

end AlgebraicGeometry.EllipticCurve
