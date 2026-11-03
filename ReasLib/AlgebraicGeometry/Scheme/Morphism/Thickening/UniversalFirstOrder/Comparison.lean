/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.Rebase
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening.UniversalFirstOrder

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening.IsUniversalFirstOrder

variable {X Y : Scheme.{u}} (g : X ⟶ Y)
  (T : Thickening.Over X) (U : Thickening.Over Y)
  [IsFirstOrderThickening ((CategoryTheory.Over.forget X).map T.hom)]
  [IsUniversalFirstOrder U]
  (f : T.left.left ⟶ U.left.left) (sq : CommSq f T.left.hom U.left.hom g)

end AlgebraicGeometry.Thickening.IsUniversalFirstOrder
