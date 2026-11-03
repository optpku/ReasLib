/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Differentials.DividedPower
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

/-!
# Canonical divided-power relative differentials

The differential relations on affine sections generate a subpresheaf of ordinary relative
differentials. Sheafifying its inclusion and taking the cokernel gives the canonical
divided-power differential module.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open scoped AlgebraicGeometry RelativeDerivation

universe u

noncomputable section

namespace DividedPowerScheme.RelativeDifferentials

variable (T : DividedPowerScheme.{u}) (S : Scheme.{u}) (f : T.scheme ⟶ S)

end DividedPowerScheme.RelativeDifferentials
