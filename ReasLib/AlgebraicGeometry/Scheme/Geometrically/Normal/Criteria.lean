/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Data.List.TFAE
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Geometrically.Normal
public import ReasLib.AlgebraicGeometry.Scheme.Normal
public import ReasLib.FieldTheory.PurelyInseparable.PerfectClosure
public import ReasLib.RingTheory.Normal.GeometricallyNormal.FieldTests

/-!
# Criteria for geometrically normal schemes over a field

This leaf gives field-extension, affine-open, and perfect-closure criteria for
geometric normality of a scheme over a field.
-/

@[expose] public section

open CategoryTheory
open scoped AlgebraicGeometry PerfectClosure

noncomputable section

universe u

namespace AlgebraicGeometry.SchemeOverField

variable {k : Type u} [Field k]

end AlgebraicGeometry.SchemeOverField
