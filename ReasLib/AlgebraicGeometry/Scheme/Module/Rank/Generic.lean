/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Topology.Sheaves.Abelian.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Free
public import Mathlib.Data.List.TFAE

/-!
# Generic rank of a scheme module

On an integral scheme `X`, `genericRank` is the dimension of the stalk
of a module sheaf at the generic point, viewed as a vector space over the
function field of `X`. The rank is a cardinal and is defined for arbitrary
module sheaves on `X`.
-/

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
