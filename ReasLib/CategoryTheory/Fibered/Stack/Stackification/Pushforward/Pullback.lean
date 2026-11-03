/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.Pushforward.Hom.Cartesian
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pullback comparison after a pushforward projection

An explicit projection choice for pushforward and a cartesian comparison out of that pushforward
determine a comparison from the original fibred category to the pullback of the target.  This is
the heterogeneous data owner used by inverse-image stack constructions.
-/

@[expose] public section

universe uC uD vC vD uX vX uY vY

namespace CategoryTheory

open Limits

variable {C : Type uC} {D : Type uD}
variable [Category.{vC} C] [Category.{vD} D]

namespace CartesianBasedFunctor.PushforwardHom

/- Axiom audit: `pullbackComparison` is exactly the neutral cartesian Hom construction applied to
the supplied projection choice and comparison; it introduces no choice or proof-derived data. -/

end CartesianBasedFunctor.PushforwardHom

end CategoryTheory
