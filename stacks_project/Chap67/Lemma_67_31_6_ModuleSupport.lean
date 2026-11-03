/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Sheaf.Support
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Support

/-!
# Support of abelian sheaves and module sheaves

The geometric stalk and support API is provided by the shared sheaf and module owners.
-/

open CategoryTheory AlgebraicGeometry AlgebraicSpace Opposite
open CategoryTheory.Limits
open AlgebraicGeometry.AlgebraicSpace.Modules

universe u

#check (AlgebraicGeometry.AlgebraicSpace.abelianSheafSupport :
    ∀ {S : Scheme.{u}} {X : AlgebraicSpace S} (F : Sheaf (smallEtaleTopology X) AddCommGrpCat.{u}),
      Set (Points X))

