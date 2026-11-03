/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.CategoryTheory.Sites.GlobalSections
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Stalk.Exact
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Basic
public import ReasLib.CategoryTheory.Sites.AbelianSheaf.Additive
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Underlying additive sheaves of modules

This is the canonical bridge from sheaves of modules on a ringed site to additive sheaves and
additive presheaves.  It is deliberately independent of chapter files so cohomology, sections,
and direct-image comparisons can share the same forgetful functor.
-/

open CategoryTheory CategoryTheory.Limits

noncomputable section

universe z u v w

namespace RingedSite.Hom

end RingedSite.Hom
