/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.IdentityRelocalization

/-! # Left Kan extensions for comparison of topologies on algebraic spaces

Both fppf and ph comparison functors use the identity on the big étale slice.
Their common instance is enabled when this module is imported.
-/

public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/-- The opposite identity functor admits left Kan extensions of type-valued
presheaves. -/
instance identity_op_hasLeftKanExtension {S : Scheme.{u}} (X : AlgebraicSpace S)
    (P : (Over X)ᵒᵖ ⥤ Type (u + 1)) :
    (𝟭 (Over X)).op.HasLeftKanExtension P :=
  Functor.HasLeftKanExtension.mk P P.leftUnitor.inv

end AlgebraicGeometry.AlgebraicSpace
