/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.ProjectionFormula.ClosedEmbedding
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Normal
public import ReasLib.CategoryTheory.Monoidal.Adjunction.SupportedTensor

/-!
# Derived duality for effective Cartier divisors

This module identifies the derived dual of the structure sheaf of an effective Cartier divisor
with its shifted normal sheaf.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open CategoryTheory.MonoidalCategory
open AlgebraicGeometry.RingedSpace.ModuleDerived

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme

namespace EffectiveCartierDuality

variable {X D : Scheme.{u}} (i : D ⟶ X) 

end EffectiveCartierDuality

end AlgebraicGeometry.Scheme
