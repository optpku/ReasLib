/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Descent
public import ReasLib.AlgebraicGeometry.Scheme.Module.Flat.Transitivity

/-!
# Base change of relatively flat module sheaves on schemes

This module records preservation of relative flatness for a quasi-coherent module sheaf under
pullback along the first projection of a scheme pullback.
-/

@[expose] public section

open CategoryTheory Limits
open scoped AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {S X S' : Scheme} (f : X ⟶ S) (g : S' ⟶ S)

end AlgebraicGeometry.Scheme.Modules
