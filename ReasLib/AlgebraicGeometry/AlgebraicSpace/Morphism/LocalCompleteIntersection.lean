/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.LocalCompleteIntersection

/-!
# Local complete intersection morphisms of algebraic spaces

Local complete intersection morphisms of algebraic spaces are tested on étale
scheme squares.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry MorphismProperty

universe u

namespace AlgebraicGeometry.AlgebraicSpace

namespace IsLocalCompleteIntersection

end IsLocalCompleteIntersection

namespace KoszulAt

end KoszulAt

end AlgebraicGeometry.AlgebraicSpace
