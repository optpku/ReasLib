/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Noetherian
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Pullback
public import ReasLib.AlgebraicGeometry.GroupoidsOver.VersalAt
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProper.Predeformation

/-!
# Versality of `Spaces'_{fp, flat, proper}` at finite type points

The cartesian restriction of an object of `FpFlatProperGroupoids S` along a
morphism of test schemes, the induced morphism `hat` of predeformation
categories at a residue field, and the resulting pointwise versality
predicate. Hom-types of `FpFlatProperGroupoids S` live in `Type (u + 1)`, so
this cannot be an instance of `AlgebraicGeometry.GroupoidsOver.IsVersalAt`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace Functor
open CategoryTheory.Limits
open AlgebraicGeometry.GroupoidsOver
  (residueFieldType fromResidueField )
open AlgebraicGeometry.GroupoidsOver.Predeformation
  (specOver  )
open AlgebraicGeometry.AlgebraicSpace.Spaces
open scoped BasedFunctor

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids

variable {S : Scheme.{u}} {U : Scheme.{u}} (hU : U ⟶ S)

end AlgebraicGeometry.AlgebraicSpace.Spaces.FpFlatProperGroupoids
