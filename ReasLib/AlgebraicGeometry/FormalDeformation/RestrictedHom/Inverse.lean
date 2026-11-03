/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom
public import ReasLib.AlgebraicGeometry.FormalDeformation.Along
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Nilpotency
public import ReasLib.AlgebraicGeometry.FormalDeformation.ArtinianLocal.Coimage
public import ReasLib.AlgebraicGeometry.FormalDeformation.CompleteLocal.Truncation

/-!
# Nilpotency factorization and the explicit inverse `underline ξ`

An object `α : R ⟶ inclusion.obj A` of `underline R |_{C_Λ}` factors uniquely through
the identity truncation of `R` at the nilpotency index of `A`. Pushing the corresponding
stage of a formal object along that factor yields the cofibered quasi-inverse of
`fromRestrictedHom`. Truncation index `n` denotes the quotient by the power `n + 1`;
thus `nilpotencyIndex A + 1` is the least vanishing positive exponent.
-/

@[expose] public section

open CategoryTheory IsLocalRing Opposite ArtinianLocalAlgCat CompleteLocalAlgCat
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

noncomputable section

set_option backward.privateInPublic true

end

end FormalObject
