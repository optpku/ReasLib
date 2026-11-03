/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.GeometricGenus

@[expose] public section

open CategoryTheory

universe u

#check
  (AlgebraicGeometry.SchemeOverField.oneDimensionalComponent :
    ∀ {k : Type u} [Field k] (X : AlgebraicGeometry.SchemeOverField k)
      (Z : irreducibleComponents X.left)
      (_ : topologicalKrullDim
        (X.left.irreducibleComponentSubscheme Z) = 1),
      AlgebraicGeometry.SchemeOverField k)

