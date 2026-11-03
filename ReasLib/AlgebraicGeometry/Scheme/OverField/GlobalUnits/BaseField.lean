/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.OverField.BaseField
public import ReasLib.AlgebraicGeometry.Scheme.OverField.GlobalUnits.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Integral

/-!
# Base-field criteria for finite global unit quotients

This leaf separates the common connected-reduced geometric hypotheses from
the alternative conditions that identify the base field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.SchemeOverField.GlobalUnits

variable {k : Type u} [Field k]

namespace GlobalSections

end GlobalSections

namespace FunctionField

end FunctionField

namespace ClosedPointResidues

end ClosedPointResidues

end AlgebraicGeometry.SchemeOverField.GlobalUnits
