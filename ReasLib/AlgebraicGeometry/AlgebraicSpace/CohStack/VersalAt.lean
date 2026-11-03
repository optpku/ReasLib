/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.CohStack.Predeformation
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt

/-!
# Versality of coherent sheaves at finite type points

The cartesian restriction of an object of `CohStack f` along a morphism of test
schemes, the induced morphism `hat` of predeformation categories at a residue
field, and the resulting versality predicate. Hom-types of `Obj f`
live in `Type (u + 1)`, so this cannot be an instance of
`AlgebraicGeometry.GroupoidsOver.IsVersalAt`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Functor
open AlgebraicGeometry.GroupoidsOver
  (residueFieldType fromResidueField )
open AlgebraicGeometry.GroupoidsOver.Predeformation
  (specOver  )
open AlgebraicGeometry.AlgebraicSpace.CohStack
open scoped BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.CohStack

variable {S : Scheme.{u}} {X : AlgebraicSpace S}
variable (f : X ⟶ ofOver (Over.mk (𝟙 S))) [FinitePresentation f]

variable {U : Scheme.{u}} (hU : U ⟶ S)

end AlgebraicGeometry.AlgebraicSpace.CohStack
