/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree
public import ReasLib.AlgebraicGeometry.Scheme.FieldExtension.Dimension
public import ReasLib.AlgebraicGeometry.Scheme.Module.Cohomology.EulerCharacteristic.BaseChange

/-!
# Degrees of vector bundles under field extension

This file records invariance of the degree of a finite locally free module on a proper curve
after extending the base field.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {k k' : Type u} [Field k] [Field k'] [Algebra k k']
variable {X : Scheme.{u}} {n : ℕ}

end AlgebraicGeometry.Scheme.Modules
