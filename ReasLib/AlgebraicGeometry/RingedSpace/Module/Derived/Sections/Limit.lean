/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Sections
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.InverseSystem.MittagLeffler
public import ReasLib.CategoryTheory.Pretriangulated.HomotopyLimit.Definition
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Exact.Homology
import Mathlib.Algebra.Category.ModuleCat.Limits
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived limits of open sections

This leaf is the ringed-space specialization of the sequential derived-limit API.  The ordinary
open-section functor and its underlying additive functor are the canonical owners; countable-limit
preservation is installed once here so later statements do not rebuild local instances.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open Opposite TopologicalSpace AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ModuleDerived.Sections.Limit

variable (X : RingedSpace.{u}) (U : Opens X.carrier)

/-- The module-valued open-section functor, named at the derived-limit layer. -/
@[stacks 0D60 "module-valued open sections functor"]
abbrev sectionsFunctor : X.Modules ⥤ ModuleCat (sectionsRingOnOpen X U) :=
  moduleSectionsEvaluationFunctor X U

/-- The underlying additive open-section functor, named at the derived-limit layer. -/
@[stacks 0D60 "underlying additive open sections functor"]
abbrev underlyingFunctor : X.Modules ⥤ AddCommGrpCat.{u} :=
  moduleSectionsAsAbelianFunctor X U

end AlgebraicGeometry.RingedSpace.ModuleDerived.Sections.Limit

end
