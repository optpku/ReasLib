/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicStack.Sites.Precoverage

/-! Compatibility checks for the inclusion properties of Lemma 103.14.2. -/

@[expose] public section
open AlgebraicGeometry AlgebraicGeometry.GroupoidsOver CategoryTheory
universe u z
namespace AlgebraicGeometry.AlgebraicStack
variable {S : Scheme.{u}}

#check (AlgebraicGeometry.AlgebraicStack.inheritedFppfTopology_hasWeakSheafify :
  ∀ (X : GroupoidsOver S) [UnivLE.{u + 1, z}],
    HasWeakSheafify (inheritedFppfTopology X) AddCommGrpCat.{z})

end AlgebraicGeometry.AlgebraicStack
