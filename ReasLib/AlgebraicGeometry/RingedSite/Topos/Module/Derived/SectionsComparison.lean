/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSite.Topos.Module.Derived.Pushforward
public import ReasLib.AlgebraicGeometry.RingedSite.Module.GlobalSections.Derived
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Exact
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# Derived sections and direct image on ringed topoi

This module collects the imports for comparing sections across morphisms of ringed topoi.
It brings together module-valued global sections, derived global and objectwise sections
on ringed sites, and derived direct image. It also re-exports exact change-of-rings
functors, including restriction of scalars.
-/

@[expose] public section

open CategoryTheory ComplexShape

universe uX vX uY vY w

namespace RingedSite.ToposHom

-- Local instance justification (defeq pin): derived presentations must be Hom.ModuleDerived, rather than a newly chosen localization.

-- Local instance justification (proof-local temporary data): homotopy lifts use the canonical additivity theorem for module-valued sections.

-- Local instance justification (defeq pin): sections units must use the existence certificate defining Hom.moduleDerivedGlobalSections.

variable [UnivLE.{uX, w}] [UnivLE.{uY, w}]
variable [UnivLE.{max uX vX, w}] [UnivLE.{max uY vY, w}]

end RingedSite.ToposHom
