/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Closed.InverseImage
import StacksCheckRecall

@[expose]
public section

open CategoryTheory AlgebraicGeometry Limits

universe u

/- Definition 67.13.2: for a morphism `f : Y ⟶ X` of algebraic spaces over a scheme
`S` and a closed subspace `Z` of `X`, the inverse image `f⁻¹(Z)` is the closed
subspace `Z ×_X Y` of `Y`. -/
@[stacks 083Q] #check (AlgebraicGeometry.AlgebraicSpace.inverseImage :
  ∀ {S : Scheme.{u}} {X Y Z : AlgebraicGeometry.AlgebraicSpace S}
    (f : Y ⟶ X) (i : Z ⟶ X)
      [AlgebraicGeometry.AlgebraicSpace.IsClosedImmersion i],
    AlgebraicGeometry.AlgebraicSpace S)

