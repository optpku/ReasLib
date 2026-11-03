/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.CategoryTheory.Fibered.Presheaf.Sheaf
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Module.SmallEtale

/-!
# Locally quasi-coherent modules on a groupoid fibration

A presheaf of `𝒪_X`-modules on a category fibred in groupoids is locally
quasi-coherent when it is an étale sheaf and every restriction to a small
étale site `U_étale` is quasi-coherent.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.Scheme.AssociatedModule

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

variable {S : Scheme.{u}} {X : GroupoidsOver S}

end AlgebraicGeometry.GroupoidsOver
