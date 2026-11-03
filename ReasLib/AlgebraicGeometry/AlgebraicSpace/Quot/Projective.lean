/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Limits
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.FunctorOfPoints.Proper
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.ProjectiveSpace.Twist
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Quot.RationalHilbert

/-!
# Hilbert Quot functors on projective space over the integers

Quotients of finite free sheaves on projective space with a fixed rational
Hilbert polynomial form a functor proper over `Spec(ℤ)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open AlgebraicGeometry.AlgebraicSpace Opposite

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Quot

/-- `Spec(ℤ)` viewed as an algebraic space over the terminal scheme. -/
abbrev specInt : AlgebraicSpace (⊤_ Scheme.{u}) :=
  ofOver (Over.mk (𝟙 (⊤_ Scheme.{u})))

end AlgebraicGeometry.AlgebraicSpace.Quot
