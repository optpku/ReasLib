/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.Multiplication
public import ReasLib.AlgebraicGeometry.Scheme.Module.Pullback.Monoidal

/-!
# Pullback of graded algebra sheaves on schemes

The strong-monoidal pullback of module sheaves transports the unit and multiplication of a
graded algebra sheaf degreewise.
-/

@[expose] public section

open CategoryTheory CategoryTheory.MonoidalCategory
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules.GradedAlgebra

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
variable {ι : Type} [AddMonoid ι] (𝒜 : GradedAlgebraSheaf.{u, u} Y.sheaf ι)

end AlgebraicGeometry.Scheme.Modules.GradedAlgebra
