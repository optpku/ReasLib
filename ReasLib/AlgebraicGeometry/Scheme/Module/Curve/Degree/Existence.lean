/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.Curve.Degree

/-!
# Degree of vector bundles on proper curves

This module re-exports the degree theory for finite locally free sheaves on
proper curves, where degree is expressed in terms of the Euler characteristics
of the sheaf and the structure sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Hom

variable {k : Type u} [Field k]
variable {X : Scheme.{u}}

end AlgebraicGeometry.Scheme.Hom
