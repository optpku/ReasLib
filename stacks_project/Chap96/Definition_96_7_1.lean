/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Basic
import StacksCheckRecall

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u z

/- Definition 96.7.1 (1): let `X` be a category fibred in groupoids over
`(Sch/S)_fppf`. A presheaf of modules on `X` is a presheaf of `𝒪_X`-modules.
The category of presheaves of modules is denoted `PMod(𝒪_X)`. -/

/- Definition 96.7.1 (2): a presheaf of modules `F` is an `𝒪_X`-module, or more
precisely a sheaf of `𝒪_X`-modules, if `F` is an fppf sheaf. The category of
`𝒪_X`-modules is denoted `Mod(𝒪_X)`. -/

variable {S : Scheme.{u}} (X : GroupoidsOver S)

/- Morphisms of presheaves of `𝒪_X`-modules are morphisms in
`PresheafOfModules (structureSheaf X).obj`. -/

/- Forgetting the module structure gives the underlying abelian presheaf. -/

/- Morphisms of sheaves of `𝒪_X`-modules are morphisms in
`SheafOfModules (structureSheaf X)`. -/

/- The canonical forgetful functor remembers the underlying module presheaf. -/

/- The canonical forgetful functor remembers the underlying fppf sheaf of
abelian groups. -/

