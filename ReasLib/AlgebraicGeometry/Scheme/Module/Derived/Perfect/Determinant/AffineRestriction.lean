/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.Perfect.Determinant.ScalarChange
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Complex.Perfect
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.KFlatResolution
public import ReasLib.Algebra.Homology.DerivedCategory.Monoidal.KFlat
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Graded.IntMonoidal
public import ReasLib.CategoryTheory.Functor.Derived.ComputesAt.Subset.Left
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
public import ReasLib.Algebra.Homology.CochainComplex.Monoidal.Closed
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Site
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Quasicoherent
public import ReasLib.AlgebraicGeometry.Scheme.GlobalSections
public import ReasLib.CategoryTheory.DerivedCategory.CohomologyIn.Basic
public import ReasLib.AlgebraicGeometry.Scheme.Module.Derived.Quasicoherent.Pullback
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed

/-!
# Restriction of module sections over affine opens

For an inclusion $V \subseteq U$ of opens, the structure sheaf gives a ring
map from sections on $U$ to sections on $V$. Restricting scalars along this
map makes restriction of module sections a natural transformation of functors
to modules over the ring of sections on $U$. This supplies the section
restriction used for affine determinant comparisons.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace

noncomputable section

universe u

namespace ActualAffineRestriction

variable (X : Scheme.{u})

-- Local instance justification (defeq pin): use the ringed-space homology witness carried by the imported derived-section unit.
local instance : CategoryWithHomology X.Modules :=
  RingedSpace.ringedSpaceModules_categoryWithHomology X.toRingedSpace

-- Local instance justification (defeq pin): use the ringed-space localization model in all components of the derived-section unit.
local instance : HasDerivedCategory X.Modules :=
  RingedSpace.ringedSpaceModules_hasDerivedCategory X.toRingedSpace

def ringMap {U V : X.Opens} (h : V ≤ U) : Γ(X, U) →+* Γ(X, V) :=
  (X.presheaf.map (homOfLE h).op).hom

abbrev evaluation (U : X.Opens) :=
  RingedSpace.moduleSectionsEvaluationFunctor X.toRingedSpace U

/-- Actual restriction of sections, with its actual ring scalar map. -/
def restriction {U V : X.Opens} (h : V ≤ U) :
    evaluation X U ⟶ evaluation X V ⋙ ModuleCat.restrictScalars (ringMap X h) :=
  Functor.whiskerLeft (SheafOfModules.forget X.ringCatSheaf)
    (PresheafOfModules.restriction X.ringCatSheaf.obj (homOfLE h).op)

end ActualAffineRestriction
