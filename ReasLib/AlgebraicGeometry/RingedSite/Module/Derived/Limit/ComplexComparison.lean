/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.ComplexTower
public import ReasLib.CategoryTheory.DerivedCategory.Limit.MilnorTriangle
public import ReasLib.CategoryTheory.Sites.EnoughObjects
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomology comparison for complex towers

This leaf owns the two canonical maps attached to a sequential inverse system of complexes of
modules on a ringed site:

* `comparison` is the cohomology-sheaf map produced by `limit.post`;
* `projection` is the stage projection from the inverse limit of cohomology sheaves.

The basiswise hypotheses are kept as separate, atomic statements.  The chapter-facing names in
`RingedSite.Hom` are compatibility bridges; downstream developments should prefer the shorter
names in `RingedSite.Hom.ModuleSections.Limit`.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open RingedSite
open RingedSite.Hom.ModuleSections.Underlying

noncomputable section

universe z u v w

namespace RingedSite.Hom.ModuleSections.Limit

end RingedSite.Hom.ModuleSections.Limit

/- Compatibility names for the chapter-facing API.  These declarations deliberately retain the
  old spelling while delegating ownership to the shorter `ModuleSections.Limit` namespace. -/
namespace RingedSite.Hom

end RingedSite.Hom
