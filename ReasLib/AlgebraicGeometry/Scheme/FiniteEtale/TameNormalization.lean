/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Normalization
public import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced
public import ReasLib.AlgebraicGeometry.Scheme.Divisor.EffectiveCartier.Complement
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Abhyankar
public import ReasLib.AlgebraicGeometry.Scheme.Morphism.FiniteLocallyFree.Basic

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped AlgebraicGeometry

@[expose] public section

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X D : Scheme.{u}} [IsLocallyNoetherian X] (i : D ⟶ X)
variable  [Scheme.Regular D]

end AlgebraicGeometry.Scheme.FiniteEtale
