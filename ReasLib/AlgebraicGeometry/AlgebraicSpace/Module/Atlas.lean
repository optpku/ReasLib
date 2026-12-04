/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.EtaleSite.SmallSheafification
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.StructureSheaf.CommRing
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Localization.Equivalence

/-!
# Atlas-site tools for modules on algebraic spaces

This module re-exports the framework for derived modules on algebraic spaces,
sheafification via a small dense étale atlas site, and the commutative structure
sheaf on the small étale site. It also re-exports Mathlib's tools for exact
functors on derived categories and equivalences of categorical localizations.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

noncomputable section

set_option backward.privateInPublic true
set_option maxHeartbeats 800000

universe u

namespace AlgebraicGeometry.AlgebraicSpace.Modules.Atlas

variable {S : Scheme.{u}} (X : AlgebraicSpace S)

set_option backward.isDefEq.respectTransparency false

end AlgebraicGeometry.AlgebraicSpace.Modules.Atlas
