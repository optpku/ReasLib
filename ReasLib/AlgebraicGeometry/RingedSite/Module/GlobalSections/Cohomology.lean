/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.AddCommGrpCat
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Additive
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Basic
public import Mathlib.CategoryTheory.Abelian.RightDerived
import Mathlib.Tactic.CrossRefAttribute

/-!
# Global cohomology of module sheaves on ringed sites

Module-valued global cohomology is `Ext` from the structure sheaf, regarded as the unit module.
This file exposes the functor, its value, and its action on morphisms so later constructions can
use one canonical owner instead of repeating the `Ext` expression.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Abelian

noncomputable section

universe u v w

namespace RingedSite.Hom

end RingedSite.Hom
