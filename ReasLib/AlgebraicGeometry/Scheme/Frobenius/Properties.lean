/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Frobenius.Relative
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.ResidueField
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Cancellation
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.UniversalHomeomorphism.Radicial

/-!
# Properties of absolute and relative Frobenius

This leaf gathers the standard universal-homeomorphism, integrality,
pure-inseparability, and finite-type consequences of Frobenius morphisms.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section

variable {p : ℕ} [Fact p.Prime]
variable {X : Scheme.{u}} [Scheme.IsCharP X p]

end

namespace Scheme.Hom

section

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Scheme.IsCharP S p]

end

section

variable {p : ℕ} [Fact p.Prime]
variable {X S : Scheme.{u}} (f : X ⟶ S)
variable [Scheme.IsCharP S p]

end

end Scheme.Hom
end AlgebraicGeometry
