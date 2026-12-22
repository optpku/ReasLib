/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.BasedCategory.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Fiber
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Categorical.Basic
public import ReasLib.CategoryTheory.Fibered.BasedCategory.NaturalIso
import Mathlib.Tactic.CrossRefAttribute

/-!
# Pairing based functors into the relative product

Two based functors `F : A ⥤ᵇ X` and `G : A ⥤ᵇ Y` determine a canonical based functor from
`A` to the pseudo-pullback of `X.toBase` and `Y.toBase`. This is the relative-product analogue
of `Functor.prod'`: it retains the common base object and records the canonical comparison
between the two equal images in the base.
-/

@[expose] public section

universe u v uA vA uX vX uY vY

namespace CategoryTheory
namespace BasedCategory.PseudoPullback

open Functor.Fiber
open scoped BasedFunctor

variable {C : Type u} [Category.{v} C]
variable {A : BasedCategory.{vA, uA} C}
variable {X : BasedCategory.{vX, uX} C}
variable {Y : BasedCategory.{vY, uY} C}

section PairImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

variable (F : A ⥤ᵇ X) (G : A ⥤ᵇ Y)

/-- The canonical base isomorphism between the images of an object under two based functors. -/
private def pairBaseIso (a : A.obj) : X.p.obj (F.obj a) ≅ Y.p.obj (G.obj a) :=
  eqToIso ((F.w_obj a).trans (G.w_obj a).symm)

end Implementation

end PairImplementation

section PairComputations

variable (F : A ⥤ᵇ X) (G : A ⥤ᵇ Y)

end PairComputations

end BasedCategory.PseudoPullback
end CategoryTheory
