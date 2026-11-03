/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Meromorphic.Sections
import StacksCheckRecall

@[expose] public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite
open PresheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

/- Definition 71.10.3 (1)
Let `S` be a scheme. Let `X` be an algebraic space over `S`. Let `ℱ` be a sheaf of `𝒪_X`-modules
on `X_étale`. We denote `𝒦_X(ℱ)` the sheaf of `𝒦_X`-modules which is the sheafification of the
presheaf `U ↦ 𝒮(U)⁻¹ ℱ(U)`. Equivalently `𝒦_X(ℱ) = ℱ ⊗_{𝒪_X} 𝒦_X`. -/

/- Definition 71.10.3 (2)
A meromorphic section of `ℱ` is a global section of `𝒦_X(ℱ)`. -/

end AlgebraicGeometry.AlgebraicSpace
