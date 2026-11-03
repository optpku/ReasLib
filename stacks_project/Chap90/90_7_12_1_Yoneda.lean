/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.FormalDeformation.RestrictedHom

/-!
# Yoneda evaluation of restricted coyoneda morphisms

A based morphism from the category of elements of `restrictedCoyoneda R` to a
category cofibered in groupoids over `C_Λ` is evaluated on the identity
truncations of `R` to produce a formal object in the completion fibre over `R`.
-/

@[expose] public section

open CategoryTheory
open scoped BasedFunctor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]
variable {F : Type v} [Category.{v} F]

namespace FormalObject

open CompleteLocalAlgCat

end FormalObject
