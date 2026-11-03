/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Monoidal
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.FlatRestriction
public import ReasLib.AlgebraicGeometry.AlgebraicStack.Module.Quasicoherent.FlatCover

/-! # Symmetric monoidal quasi-coherent coreflection -/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite
open FiberedCategoryOver.Groupoids Functor.Fiber

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}}

namespace LQCohFbc

end LQCohFbc

end AlgebraicGeometry.GroupoidsOver
