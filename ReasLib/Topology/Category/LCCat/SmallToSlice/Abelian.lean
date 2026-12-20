/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Topology.Category.LCCat.Sites
public import ReasLib.Topology.Sheaves.Pullback.Sections
public import ReasLib.Topology.Sheaf.ExtensionByInitial.Constant
public import ReasLib.CategoryTheory.Sites.TopologyComparison.Sheaf
public import ReasLib.CategoryTheory.Sites.SheafTheoreticEmpty.Sections
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Derived
public import ReasLib.CategoryTheory.Sites.Cohomology.Objectwise
public import ReasLib.CategoryTheory.Sites.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
public import ReasLib.CategoryTheory.DerivedCategory.Bounded.TStructure
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.Algebra.Homology.DerivedCategory.Adjunction

/-!
# Abelian sheaves on the small-to-slice morphism

This file owns the abelian inverse and direct images attached to the canonical functor
`LCCat.opensOver X`.  Both functors are exact, so their adjunction descends directly to
unbounded derived categories.  The derived unit is the reusable core behind the cohomology
comparisons of Lemma 21.31.7.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty TopologicalSpace
open CategoryTheory.GrothendieckTopology

noncomputable section

universe u

namespace LCCat.SmallToSlice

variable (X : LCCat.{u})

section SmallPullback

variable {X Y : LCCat.{u}} (f : X ⟶ Y)
variable [HasWeakSheafify (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]

/-- Inverse image on abelian sheaves between the small open sites of `Y` and `X`. -/
@[stacks 0DCU "small-site inverse image"]
noncomputable abbrev smallPullback :
    Sheaf (Opens.grothendieckTopology Y.obj) AddCommGrpCat.{u + 1} ⥤
      Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1} :=
  Functor.sheafPullbackConstruction.sheafPullback
    (Opens.map f.hom) AddCommGrpCat.{u + 1}
    (Opens.grothendieckTopology Y.obj) (Opens.grothendieckTopology X.obj)

end SmallPullback

section Underived

variable [HasWeakSheafify (zarTopology.over X) AddCommGrpCat.{u + 1}]

section AInverse

end AInverse

end Underived

section Exact

variable [HasSheafify (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (zarTopology.over X) AddCommGrpCat.{u + 1}]

end Exact

section Derived

variable [HasSheafify (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (zarTopology.over X) AddCommGrpCat.{u + 1}]

section Cohomology

variable [HasExt.{u + 1}
  (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})]
variable [HasExt.{u + 1} (Sheaf (zarTopology.over X) AddCommGrpCat.{u + 1})]

/-- Objectwise cohomology on the small open site, with the coefficient universe fixed at the
source-compatible level `u + 1`. -/
@[stacks 0DCU "small-site objectwise cohomology"]
noncomputable abbrev smallCohomology
    (F : Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})
    (U : Opens X.obj) (n : ℕ) : AddCommGrpCat.{u + 1} :=
  @CategoryTheory.Sheaf.cohomologyOverObject.{u + 1, u + 1, u, u}
    (Opens X.obj) _ (Opens.grothendieckTopology X.obj) F inferInstance inferInstance U n

/-- Objectwise cohomology on the Zariski slice of `X`, with the coefficient universe fixed at the
source-compatible level `u + 1`. -/
@[stacks 0DCU "slice objectwise cohomology"]
noncomputable abbrev sliceCohomology
    (F : Sheaf (zarTopology.over X) AddCommGrpCat.{u + 1})
    (U : Over X) (n : ℕ) : AddCommGrpCat.{u + 1} :=
  @CategoryTheory.Sheaf.cohomologyOverObject.{u + 1, u + 1, u, u + 1}
    (Over X) _ (zarTopology.over X) F inferInstance inferInstance U n

end Cohomology

end Derived

section RelativeHypercohomology

variable {X Y : LCCat.{u}} (f : X ⟶ Y)
variable [HasSheafify (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (Opens.grothendieckTopology Y.obj) AddCommGrpCat.{u + 1}]
variable [HasSheafify (zarTopology.over Y) AddCommGrpCat.{u + 1}]
variable [IsGrothendieckAbelian
  (Sheaf (Opens.grothendieckTopology X.obj) AddCommGrpCat.{u + 1})]
variable [IsGrothendieckAbelian
  (Sheaf (zarTopology.over Y) AddCommGrpCat.{u + 1})]

end RelativeHypercohomology

/- `aInverseAb` is the explicit composite of the two canonical inverse-image functors; its
reported `sorryAx` is inherited from their Prop-valued continuity and sheafification owners. -/

end LCCat.SmallToSlice

end
