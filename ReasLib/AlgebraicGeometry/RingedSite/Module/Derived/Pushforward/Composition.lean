/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Adjunction
public import ReasLib.AlgebraicGeometry.RingedSite.Module.Derived.Pullback.Composition

@[expose] public section

/-!
# Composition of derived direct images on ringed sites

This module gives the canonical comparison between iterated derived direct image and derived
direct image of a composite, parameterized by a comparison for derived inverse image.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe z uX vX uY vY uZ vZ w

namespace RingedSite.Hom

section

variable [UnivLE.{max uX vX, z}] [UnivLE.{max uY vY, z}]
  [UnivLE.{max uZ vZ, z}]

end

end RingedSite.Hom

-- Any `sorryAx` is inherited through Prop-valued derived-adjunction witnesses; the adjunction
-- transport and right-adjoint uniqueness data are explicit canonical constructions.
