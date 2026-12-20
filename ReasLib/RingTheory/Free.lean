/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.LinearAlgebra.FreeModule.Basic

/-!
# Free ring homomorphisms

A ring homomorphism `f : R →+* A` is free if `A` admits an `R`-basis for the
module structure induced by `f`. The predicate `RingHom.Free` expresses this
using `Module.Free` with scalar multiplication given by `r • a = f r * a`.
-/

@[expose] public section

universe u v

namespace RingHom

/-- A ring homomorphism is free when its target is a free module over its source via the
module structure induced by the homomorphism. -/
def Free {R : Type u} {A : Type v} [CommRing R] [CommRing A]
    (f : R →+* A) : Prop :=
  @Module.Free R A _ _ f.toModule

end RingHom
