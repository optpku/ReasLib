/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Abelian.SerreQuotient
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.FlatBaseChange
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Counit
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Coreflector.Exactness
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.Quasicoherent.Abelian

/-!
# Fppf Serre localization and quasi-coherent coreflection

Locally quasi-coherent fppf modules with flat base change admit a Serre
localization by parasitic objects. Restriction to the étale site followed by
quasi-coherent coreflection descends to a functor from this localization to
quasi-coherent fppf modules.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open CategoryTheory.ObjectProperty

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver.FppfModules.LQCohFbc

variable {S : Scheme.{u}}

end AlgebraicGeometry.GroupoidsOver.FppfModules.LQCohFbc
