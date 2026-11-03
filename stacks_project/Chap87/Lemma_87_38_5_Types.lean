/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.Types
public import ReasLib.AlgebraicGeometry.FormalAlgebraicSpace.LocalWeaklyAdic
public import ReasLib.AlgebraicGeometry.FormalSpectrum.AdicCompletion

/-!
# Local weak adicity

Typed compatibility checks for the canonical local weak-adicity API.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.FormalAlgebraicSpace

variable {S : Scheme.{u}} (X : (Over S)ᵒᵖ ⥤ Type u) 

end AlgebraicGeometry.FormalAlgebraicSpace
