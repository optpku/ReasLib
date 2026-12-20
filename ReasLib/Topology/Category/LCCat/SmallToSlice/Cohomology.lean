/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Category.LCCat.SmallToSlice.Abelian
public import ReasLib.Topology.Maps.Proper.QuasiProper
public import ReasLib.Topology.Sheaves.BaseChange
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Derived
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Bounded
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Cohomology
public import ReasLib.CategoryTheory.DerivedCategory.Preimage.Homology
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology on the canonical small and qc sites

This leaf owns the concrete source-facing cohomology comparisons for `LCCat`.  It keeps the
raised-universe objectwise cohomology owner and the all-integer bounded-derived sections owner
explicit, so downstream files can import the statements without importing a chapter.
-/

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.GrothendieckTopology
open TopologicalSpace
open scoped CategoryTheory CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace LCCat.SmallToSlice

section Cohomology

variable (X : LCCat.{u})
variable [HasWeakSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})]

/- The qc-side view is named separately so callers do not have to repeat the raised-universe
   `cohomologyOverObject` application in every comparison statement. -/

end Cohomology

section Hypercohomology

variable (X : LCCat.{u})
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]

variable [Functor.HasRightDerivedFunctor
  ((siteAbelianSectionsFunctor.{u, u, u + 1}
    (Opens.grothendieckTopology X.obj)
    (⊤ : Opens X.obj)).mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh)
  (HomotopyCategory.Plus.quasiIso
    (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}))]

/-- The small-site bounded-below hypercohomology in an integer degree. -/
@[stacks 09X4 "small hypercohomology view"]
noncomputable abbrev smallHypercohomology
    (K : DerivedCategory.Plus
      (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})) (n : ℤ) :
    AddCommGrpCat.{u + 1} :=
  (DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u + 1} n).obj
    ((siteAbelianSectionsBoundedBelowDerived.{u, u, u + 1}
      (Opens.grothendieckTopology X.obj) (⊤ : Opens X.obj)).obj K)

end Hypercohomology

section Constant

variable (X : LCCat.{u})
variable [HasWeakSheafify (LCCat.zarTopology.over X) AddCommGrpCat.{u + 1}]
variable [HasSheafify
  (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]

variable [HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})]

end Constant

end LCCat.SmallToSlice

end
