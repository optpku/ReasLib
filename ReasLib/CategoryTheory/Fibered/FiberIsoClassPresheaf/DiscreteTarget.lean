/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Discrete
public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.GroupoidTarget
public import ReasLib.CategoryTheory.Fibered.DiscreteFibration.PresheafEquivalence.FiberObject.Map
import Mathlib.Tactic.CrossRefAttribute

/-!
# Fiber classes mapped into discrete fibrations

This leaf owns the canonical map from the fiberwise isomorphism classes of a fibred category to
the fiber objects of a discrete fibration. The construction only needs a based functor into the
discrete target; equivalence data belongs in the separate isomorphism layer.
-/

@[expose] public section

universe w u v uS uX uY uZ vX vY vZ

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor

section SameObjectUniverse

variable {X : BasedCategory.{vX, uS} C}
variable {Y : BasedCategory.{vY, uS} C}
variable {Z : BasedCategory.{vZ, uS} C}

/- Data audit: the map is the composite of the explicit quotient action of the fiber functors and
the canonical comparison from classes in a discrete fiber to its objects. It adds no choice. -/

namespace fiberClassesMap

end fiberClassesMap

end SameObjectUniverse

section DifferentObjectUniverses

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {Z : BasedCategory.{vZ, uZ} C}

/- Data audit: this is the lifted quotient action followed by the lifted canonical comparison for
the discrete target. Its component functions are explicit and introduce no new witness choice. -/

end DifferentObjectUniverses

end BasedFunctor

end CategoryTheory
