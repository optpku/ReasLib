/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sections

/-!
# Regular meromorphic sections on algebraic spaces

A meromorphic section of an `𝒪_X`-module is regular when the induced morphism
`𝒦_X ⟶ 𝒦_X(F)` is a monomorphism.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end AlgebraicGeometry.AlgebraicSpace
