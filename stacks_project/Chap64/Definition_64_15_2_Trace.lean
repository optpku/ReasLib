/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.LinearAlgebra.Trace.GroupAlgebra

/-!
# G-trace of a finite projective group-ring module

The shared group-algebra trace API supplies the identity-coefficient map on
`Λ[G]`, its descent `ε : (Λ[G])♮ →+ Λ♮`, and the G-trace of an endomorphism
of a finite projective left `Λ[G]`-module.
-/

universe u v w

open Ring
open scoped MonoidAlgebra Ring

#check (MonoidAlgebra.coeffOne :
    ∀ {Λ : Type u} {G : Type v} [Ring Λ] [Group G], Λ[G] →+ Λ)

#check (MonoidAlgebra.epsilonPre :
    ∀ {Λ : Type u} {G : Type v} [Ring Λ] [Group G], Λ[G] →+ Λ♮)

