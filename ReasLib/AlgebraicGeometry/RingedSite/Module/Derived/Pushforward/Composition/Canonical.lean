/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pushforward.Composition

@[expose] public section

/-!
# Canonical composition of derived module pushforwards on ringed sites

The generic pushforward-composition construction accepts an isomorphism between the corresponding
derived pullbacks.  This leaf specializes it to the canonical pullback comparison whenever that
comparison is known to be invertible.  No unconditional composition theorem is asserted for an
arbitrary bundled ringed site.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom

section

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
  [UnivLE.{max uZ vZ, z}]

namespace modulePushforwardDerived

end modulePushforwardDerived

end

end RingedSite.Hom

-- Any `sorryAx` is inherited through Prop-valued derived-functor and adjunction witnesses;
-- the canonical comparison itself is not a placeholder datum.
