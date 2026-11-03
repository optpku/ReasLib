/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import ReasLib.CategoryTheory.Fibered.BasedCategory.Equivalence.Basic
public import ReasLib.AlgebraicGeometry.FormalDeformation.Completion
public import ReasLib.AlgebraicGeometry.FormalDeformation.Along
public import ReasLib.AlgebraicGeometry.FormalDeformation.FiltrationEquivalence
public import ReasLib.AlgebraicGeometry.FormalDeformation.TypesCompletion
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Nilpotency
public import ReasLib.AlgebraicGeometry.FormalDeformation.Filtration.Artinian

/-!
# Restriction of the completion to `C_Λ` and the evaluation functor `can`

Objects of `FormalObject.Restrict p` are formal objects of `p` whose complete local
base is the image of an Artinian algebra. The functor `can` evaluates a formal object
at the nilpotency stage and transports along `truncationNilpotencyIso`. A quasi-inverse
`toRestrict` realises `F` as a full subcategory of formal objects via `embed`.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite ArtinianLocalAlgCat
open scoped BasedFunctor

noncomputable section

set_option backward.privateInPublic true

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

namespace Restrict

end Restrict

end FormalObject

end
