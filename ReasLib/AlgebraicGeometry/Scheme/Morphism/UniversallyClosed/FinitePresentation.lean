/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyClosed

/-!
# Testing universal closedness after finitely presented base changes

Universal closedness of a quasi-compact morphism can be tested either after locally finitely
presented base changes or after base change to relative affine spaces of finite dimension.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.UniversallyClosed

variable {X S : Scheme.{u}} (f : X ⟶ S) [QuasiCompact f]

end AlgebraicGeometry.UniversallyClosed
