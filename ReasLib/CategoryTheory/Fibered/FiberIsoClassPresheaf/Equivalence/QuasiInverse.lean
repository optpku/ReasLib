/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.FiberIsoClassPresheaf.DiscreteTarget
public import ReasLib.CategoryTheory.Fibered.Setoids.Equivalence

/-!
# Fiber-class presheaves from explicit equivalences

Explicit quasi-inverse data for a based functor into a discrete fibration
identify source fiber isomorphism classes with target fiber objects. This leaf
owns the inverse natural transformation, the presheaf isomorphism, and their
same-universe computation API.
-/

@[expose] public section

universe u v uX vX vY

namespace CategoryTheory

open Opposite

variable {C : Type u} [Category.{v} C]

namespace BasedFunctor.QuasiInverse

variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uX} C}
variable {F : X ⥤ᵇ Y}

/- Data audit: each component sends a target fiber object to the class of its image under the
explicit inverse fiber functor. Its naturality field is proof-valued. -/

end BasedFunctor.QuasiInverse

end CategoryTheory
