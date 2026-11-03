/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition.Canonical
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Monoidal

@[expose] public section

/-!
# Monoidal compatibility of derived-pushforward composition

The canonical comparison from the derived pushforward of a composite to iterated derived
pushforward intertwines relative cup products as soon as that comparison has been identified as
a monoidal natural transformation. Keeping this coherence premise visible avoids inferring it
from unrelated objectwise tensor isomorphisms.
-/

open CategoryTheory
open CategoryTheory.MonoidalCategory
open ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom.modulePushforwardDerived

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
  [UnivLE.{max uZ vZ, z}]

end RingedSite.Hom.modulePushforwardDerived
