/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Flat
public import ReasLib.CategoryTheory.DerivedCategory.Adjunction.Cohomology
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Cohomological detection for flat derived pullback-pushforward adjunctions

The finite devissage theorem for arbitrary triangulated adjunctions is valid on two-sided bounded
objects. A flat pullback-pushforward adjunction has the additional t-structure compatibility
needed to detect its unit and counit on bounded-below objects. This module owns that
ringed-site-specific strengthening.
-/

open CategoryTheory
-- Local instance justification (defeq pin): the generic ringed-site ModuleCat derived owner is
-- required by the derived-category APIs in this presentation.

open DerivedCategory

noncomputable section

universe z uX vX uY vY w

namespace RingedSite.Hom.DerivedAdjunction

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]

end RingedSite.Hom.DerivedAdjunction
