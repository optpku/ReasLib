/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.Scheme.Module.Monoidal
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Data.List.TFAE

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.MonoidalCategory
open scoped AlgebraicGeometry

noncomputable section
universe u

namespace AlgebraicGeometry.Scheme.Modules

variable {X : Scheme.{u}} [IsIntegral X]

/-- Cardinal rank of a module sheaf on an integral scheme: vector-space
dimension of its stalk at the generic point over the function field.
The generic stalk ring is a field, canonically its own residue field. -/
noncomputable def genericRank (F : X.Modules) : Cardinal.{u} :=
  letI : Module X.functionField
      (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf (genericPoint X)) :=
    TopCat.Sheaf.ringSheafOfCommStalkModule (𝒪 := X.sheaf) F (genericPoint X)
  Module.rank X.functionField
    (TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf (genericPoint X))

end AlgebraicGeometry.Scheme.Modules
