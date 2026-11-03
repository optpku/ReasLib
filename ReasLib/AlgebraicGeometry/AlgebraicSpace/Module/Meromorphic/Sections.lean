/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.UniverseLift
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.MeromorphicFunction

/-!
# Meromorphic sections of module sheaves on algebraic spaces

For an algebraic space `X` and an `𝒪_X`-module `ℱ`, the sheaf of meromorphic sections
`𝒦_X(ℱ)` is the sheafification of the presheaf `U ↦ 𝒮_X(U)⁻¹ ℱ(U)`, equivalently
`ℱ ⊗_{𝒪_X} 𝒦_X`. A meromorphic section of `ℱ` is a global section of `𝒦_X(ℱ)`.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite
open SheafOfModules.RingedSite
open PresheafOfModules

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace

open Modules

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

end AlgebraicGeometry.AlgebraicSpace
