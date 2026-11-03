/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.LocallyFree
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.MorphismDifferentials
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiberDimension
import Mathlib.Tactic.CrossRefAttribute

/-!
# Differentials of Smooth Scheme Morphisms

The sheaf of relative differentials of a smooth morphism is finite locally free. Conversely, a
locally finite type morphism with locally free relative differentials is smooth over a field of
characteristic zero, or over a perfect field when its source is reduced. The rank of the
differentials at a point agrees with the local dimension of the corresponding fiber.
-/

@[expose] public section

open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry

variable {X S : Scheme.{u}}

end AlgebraicGeometry
