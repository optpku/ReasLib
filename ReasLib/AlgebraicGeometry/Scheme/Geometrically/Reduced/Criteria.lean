/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.OverField.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Reduced
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.PurelyInseparable
public import ReasLib.RingTheory.Nilpotent.GeometricallyReduced.TensorProduct

/-!
# Criteria for geometrically reduced schemes over a field

This leaf gives field-extension and affine-open criteria for geometric reducedness of a scheme
over a field of positive characteristic.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry PerfectClosure

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField
