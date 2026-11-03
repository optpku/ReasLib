/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.Module.FittingIdeal.Flattening
public import ReasLib.AlgebraicGeometry.Scheme.Blowup.ModulePullback
public import ReasLib.CategoryTheory.ShortComplex.KernelSequence

/-!
# Flattening perfect module sheaves by admissible blowups

A perfect module sheaf of Tor dimension at most one that has constant rank on a
scheme-theoretically dense open admits an admissible blowup with a finite locally free
quotient and a perfect kernel of Tor dimension at most one.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

end AlgebraicGeometry.Scheme.Modules
