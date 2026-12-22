/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Category.ModuleCat.FiniteFree
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Cohomology.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Support
public import ReasLib.CategoryTheory.Monoidal.Closed.Functoriality

/-!
# Dual Ext sheaves on a ringed space

For a sheaf of modules `F` and a derived object `K`, `DualExt.sheaf` in degree
`i` is the cohomology sheaf in degree `-i` of the derived internal Hom from
`F`, placed in degree zero, to `K`. The construction uses a chosen monoidal
closed structure on the derived category.

`DualExt.supportUpTo` takes the union of the supports of these sheaves over
all indices at most `i`.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.DualExt

variable {X : RingedSpace.{u}}
variable [MonoidalCategory (ModuleDerived X)]

/-- The degree-`i` dual Ext sheaf of `F` against `K`, defined by degree `-i`
cohomology of their derived internal Hom. -/
noncomputable def sheaf (H : MonoidalClosed (ModuleDerived X))
    (F : X.Modules) (K : ModuleDerived X) (i : ℤ) : X.Modules :=
  ModuleDerived.cohomologySheaf
    ((MonoidalClosed.ihomOf H
      ((DerivedCategory.singleFunctor X.Modules 0).obj F)).obj K) (-i)

/-- The cumulative support of the dual Ext sheaves in degrees at most `i`. -/
noncomputable def supportUpTo (H : MonoidalClosed (ModuleDerived X))
    (F : X.Modules) (K : ModuleDerived X) (i : ℤ) : Set X :=
  {x | ∃ j : ℤ, j ≤ i ∧ x ∈ RingedSpace.moduleSupport (sheaf H F K j)}

end AlgebraicGeometry.RingedSpace.DualExt
