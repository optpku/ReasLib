/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Morphism.Thickening

/-!
# Universal first-order thickenings

A thickening over `X` is universal to first order if its defining ideal sheaf
is square-zero and every map over `X` from the closed subscheme of a
first-order thickening to its closed subscheme extends uniquely to a map of
thickenings. `Thickening.IsUniversalFirstOrder.lift` chooses this extension
for a given map on the closed subschemes.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Thickening

/-- A thickening over `X` is universal to first order if its defining morphism is
first order and every map from the closed part of another first-order thickening
over `X` extends uniquely to a morphism of thickenings. -/
class IsUniversalFirstOrder {X : Scheme.{u}} (T : Thickening.Over X) : Prop where
  /-- The defining morphism of a universal first-order thickening is first order. -/
  isFirstOrder :
    IsFirstOrderThickening ((CategoryTheory.Over.forget X).map T.hom)
  /-- A prescribed map on the closed part extends uniquely to a morphism of
  first-order thickenings over the base. -/
  existsUniqueLift (U : Thickening.Over X)
      [IsFirstOrderThickening ((CategoryTheory.Over.forget X).map U.hom)]
      (a : U.left ⟶ T.left) :
      ∃! g : U ⟶ T, g.left = a

namespace IsUniversalFirstOrder

/-- A universal first-order thickening has a first-order defining morphism. -/
instance instIsFirstOrderThickening {X : Scheme.{u}} (T : Thickening.Over X)
    [hT : IsUniversalFirstOrder T] :
    IsFirstOrderThickening ((CategoryTheory.Over.forget X).map T.hom) :=
  hT.isFirstOrder

/-- The chosen extension of a map on the closed part to a morphism of universal
first-order thickenings. -/
noncomputable def lift {X : Scheme.{u}} {T : Thickening.Over X}
    [IsUniversalFirstOrder T] (U : Thickening.Over X)
    [IsFirstOrderThickening ((CategoryTheory.Over.forget X).map U.hom)]
    (a : U.left ⟶ T.left) : U ⟶ T :=
  (existsUniqueLift U a).choose

end IsUniversalFirstOrder

end AlgebraicGeometry.Thickening
