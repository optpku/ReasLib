/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Immersion
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Fiber

/-!
# Immersions of functors on schemes over an algebraic space

Relative representability of morphisms of `Type (u + 1)` functors on
`SchemeOver B` with respect to `uliftYoneda`, with represented pullbacks
required to be immersions of schemes.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits Opposite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} {B : AlgebraicSpace S}

/- Immersion representability on schemes over an algebraic space. -/
#check (AlgebraicGeometry.AlgebraicSpace.IsImmersionOnSchemesOver :
  {F G : (SchemeOver B)ᵒᵖ ⥤ Type (u + 1)} → (F ⟶ G) → Prop)

/- Relative representability and the immersion condition on represented pullbacks. -/

end AlgebraicGeometry.AlgebraicSpace
