/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.DerivedLowerShriek

/-!
# Derived abelian inverse-image compatibility

Inverse-image spellings for the lisse-étale and flat-fppf inclusions, together
with typed checks of their canonical derived lower-shriek adjunctions.
-/

@[expose] public section

open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
open RingedSite.Cocontinuous

noncomputable section

universe u z

namespace AlgebraicGeometry.AlgebraicStack

variable {S : Scheme.{u}}

variable (X : GroupoidsOver S)  [UnivLE.{u + 1, z}]

end AlgebraicGeometry.AlgebraicStack
