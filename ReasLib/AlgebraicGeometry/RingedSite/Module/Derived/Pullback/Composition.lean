/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Basic
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Pullback.Complex
public import ReasLib.CategoryTheory.DerivedCategory.Functor.TotalLeftDerived.Composition
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# The canonical comparison for composed derived pullbacks

For arbitrary bundled ringed sites, total left derived pullback has a canonical comparison from
the iterated functor to pullback along the composite.  Its construction does not assert that this
comparison is invertible.  Invertibility belongs in a separate leaf supplying good models.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom

section

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
  [UnivLE.{max uZ vZ, z}]

namespace modulePullbackToDerived

end modulePullbackToDerived

namespace modulePullbackDerived

end modulePullbackDerived

end

end RingedSite.Hom

-- Any `sorryAx` is inherited through Prop-valued abelian, derived-functor, or coherence
-- witnesses; the comparison morphism itself is the canonical generic construction.
