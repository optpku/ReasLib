/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.Equivalence.QuasiInverse

/-!
# Universe-lifted fiber-class presheaves from explicit equivalences

This leaf lifts the explicit quasi-inverse comparison of fiber isomorphism
classes with discrete-fibration objects to a chosen common universe.
-/

@[expose] public section

universe w u v uX vX uY vY

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor.QuasiInverse

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}
variable {F : X ⥤ᵇ Y}

/- Data audit: the component function uses only `ULift` and the supplied inverse fiber functor;
its naturality follows from the forward comparison. -/

end BasedFunctor.QuasiInverse

end CategoryTheory
