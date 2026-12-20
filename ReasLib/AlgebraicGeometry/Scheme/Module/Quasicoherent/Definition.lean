/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Quasi-coherence for scheme modules

`SheafOfModules.isQuasicoherentModule` expresses quasi-coherence for an object of
`X.Modules` using the Mathlib quasi-coherence predicate on its underlying sheaf
of modules.
-/

universe u

@[expose] public section

open AlgebraicGeometry

namespace SheafOfModules

/-- A scheme module is quasi-coherent when its underlying sheaf of modules is quasi-coherent. -/
def isQuasicoherentModule {X : Scheme.{u}} (F : X.Modules) : Prop := F.IsQuasicoherent

end SheafOfModules
