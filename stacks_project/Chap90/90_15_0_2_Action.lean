/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.DualNumber.Derivation
public import ReasLib.RingTheory.Derivation.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.DualNumber.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.TangentSpace.Action
public import ReasLib.AlgebraicGeometry.FormalDeformation.FormalObject.Orbits

/-!
# Derivation Λ k k-action on tangent spaces

A derivation `D : Derivation Λ k k` determines the dual-number automorphism `f_{1,D}` sending
`a + v ε` to `a + (v + D a) ε`. Restriction along `R → k` yields an action on
`Derivation Λ R k`, and cofibered pushforward along that automorphism acts on
`Functor.tangentSpace p`.
-/

@[expose] public section

open CategoryTheory TrivSqZeroExt
open Functor

universe u v

variable {Λ k : Type u} [CommRing Λ] [IsNoetherianRing Λ] [Field k] [Algebra Λ k]
  [Module.Finite Λ k]

section DerivationAction

variable {R : Type u} [CommRing R] [Algebra Λ R] [Algebra R k] [IsScalarTower Λ R k]

#check (Derivation.instAddActionOfCompAlgebraMap :
  AddAction (Derivation Λ k k) (Derivation Λ R k))
#check (Derivation.vadd_eq_add_compAlgebraMap :
  ∀ (D : Derivation Λ k k) (baseDerivation : Derivation Λ R k),
    D +ᵥ baseDerivation = baseDerivation + D.compAlgebraMap R)

end DerivationAction

variable {F : Type v} [Category.{v} F]

