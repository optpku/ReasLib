/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ChangeOfBase
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Points
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic

/-!
# Points of a field-extension base change of an algebraic space

A field-valued point of a field-extension base change determines a point of the
original algebraic space with the same source field. This construction descends
to the quotient spaces of points.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry CommRingCat Opposite
open AlgebraicGeometry.FieldExtension (specMap)

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.FieldExtension

end AlgebraicGeometry.AlgebraicSpace.FieldExtension
