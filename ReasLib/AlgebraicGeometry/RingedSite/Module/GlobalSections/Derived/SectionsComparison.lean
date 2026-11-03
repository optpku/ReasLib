/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived.Naturality
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Objectwise
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import ReasLib.CategoryTheory.DerivedCategory.Functor.Induced.Preadditive
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Tactic.CrossRefAttribute

/-!
# Derived sections over an object and direct image

This file owns the objectwise form of the global-sections/direct-image comparison. The
restriction-of-scalars functor is named here so all comparisons use the same ring map.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open ComplexShape

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]
variable [UnivLE.{max uY vX, w}]

namespace ModuleSections

variable [UnivLE.{uX, z}] [UnivLE.{uY, z}]

/- The following transformation transports the underived map through homotopy categories and
the canonical factorization of an exact functor through the derived category. -/

end ModuleSections

end RingedSite.Hom
