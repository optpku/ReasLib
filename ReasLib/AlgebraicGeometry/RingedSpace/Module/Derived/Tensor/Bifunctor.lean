/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Definition
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
import Mathlib.Tactic.CrossRefAttribute

/-!
# Two-variable derived tensor on a ringed space

This leaf specializes the generic bifunctorial derived tensor owner to `𝒪_X`-modules.  The
K-flat homotopy-descends condition is the only model assumption needed by the generic source; the
remaining existence statement is kept as the explicit `Has` proof boundary rather than installed
as a global instance.
-/

@[expose] public section

open AlgebraicGeometry
open CategoryTheory CategoryTheory.Limits
open ComplexShape

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor

section GlobalSections

variable (X : RingedSpace.{u})

/-- The derived category of modules over the global-sections ring of `X`. -/
@[stacks 0G76 "global-sections derived category"]
abbrev globalSectionsDerived (X : RingedSpace.{u}) :=
  DerivedCategory.{u + 1, u, u + 1}
    (ModuleCat.{u} (AlgebraicGeometry.RingedSpace.globalSectionsRing X))

/-- The degree-`n` homology functor on the derived category of global-sections modules. -/
@[stacks 0G77 "global-sections homology functor"]
abbrev globalSectionsHomology (X : RingedSpace.{u}) (n : ℤ) :
    globalSectionsDerived X ⥤ ModuleCat (AlgebraicGeometry.RingedSpace.globalSectionsRing X) :=
  DerivedCategory.homologyFunctor
    (ModuleCat (AlgebraicGeometry.RingedSpace.globalSectionsRing X)) n

end GlobalSections

section RingedSpace

variable (X : RingedSpace.{u})

/-- Pairs of quasi-isomorphisms used to derive tensor in both variables. -/
@[stacks 0G76 "ringed-space derived tensor denominators"]
abbrev qis : MorphismProperty
    (HomotopyCategory (Modules X) (up ℤ) × HomotopyCategory (Modules X) (up ℤ)) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.qis (C := Modules X)

/-- The product localization from homotopy modules to derived modules. -/
@[stacks 0G76 "ringed-space derived tensor localization"]
abbrev localization :
    (HomotopyCategory (Modules X) (up ℤ) × HomotopyCategory (Modules X) (up ℤ)) ⥤
      (ModuleDerived X × ModuleDerived X) :=
  CategoryTheory.DerivedCategory.DerivedTensor.Bifunctor.localization (C := Modules X)

end RingedSpace

section Derived

variable (X : RingedSpace.{u})

end Derived

/- The `⊗ᴸ` spelling is scoped to this owner; the named `obj` declaration remains the stable API. -/
scoped[RingedSpaceTensor] infixr:70 " ⊗ᴸ " =>
  AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor.obj

end AlgebraicGeometry.RingedSpace.ModuleDerived.Tensor
