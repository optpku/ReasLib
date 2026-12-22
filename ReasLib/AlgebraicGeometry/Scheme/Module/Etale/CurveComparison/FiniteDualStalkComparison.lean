/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Geometric
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.IntrinsicDualStalk
public import ReasLib.AlgebraicGeometry.Scheme.Module.Etale.CurveComparison.CharacterRootsCoefficient

/-!
# Connectedness of the curve in geometric dual stalk comparisons

Pass from geometric base change to the object over the algebraic closure
without changing the underlying space.
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField

/-- Both comparison constructions use the same space over the algebraic closure. -/
instance geometricModel_connected {k : Type u} [Field k] (X : SchemeOverField k)
    [ConnectedSpace (geometricBaseChange X)] : ConnectedSpace (geometricModel X).left :=
  inferInstanceAs (ConnectedSpace (geometricBaseChange X))

end AlgebraicGeometry.SchemeOverField
