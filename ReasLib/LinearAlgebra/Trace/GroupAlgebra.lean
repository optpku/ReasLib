/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Group.Basic
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.SetTheory.Cardinal.Finite
public import ReasLib.LinearAlgebra.Trace.CommutatorQuotient.FiniteProjective

/-!
# G-trace of a finite projective group-ring module

The identity-coefficient map on `Λ[G]` induces an additive map
`ε : (Λ[G])♮ →+ Λ♮`. Composing it with the finite-projective trace gives
the G-trace of an endomorphism of a finite projective left `Λ[G]`-module.
-/

@[expose] public section

noncomputable section

universe u v w

open Ring
open scoped MonoidAlgebra Ring

namespace MonoidAlgebra

variable {Λ : Type u} {G : Type v} [Ring Λ] [Group G]

/-- The additive map sending a group-ring element to its coefficient at the identity. -/
def coeffOne : Λ[G] →+ Λ :=
  (Finsupp.applyAddHom (1 : G)).comp coeffAddEquiv.toAddMonoidHom

/-- The identity-coefficient map composed with the canonical projection to `Λ♮`. -/
def epsilonPre : Λ[G] →+ Λ♮ :=
  CommutatorQuotient.mk.comp coeffOne

end MonoidAlgebra

namespace LinearMap.FiniteProjective

variable {Λ : Type u} {G : Type v} [Ring Λ] [Group G]
variable {P : Type w} [AddCommGroup P] [Module (Λ[G]) P]
variable [Module.Finite (Λ[G]) P] [Module.Projective (Λ[G]) P]

end LinearMap.FiniteProjective
