/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.Kaehler.DeRham.Connection.QuotientBaseChange
import StacksCheckRecall

@[expose] public section

open scoped TensorProduct
open CategoryTheory

universe u v

section

variable {A : Type u} [CommRing A] {B : Type v} [CommRing B] [Algebra A B]
variable {A' : Type u} [CommRing A'] {B' : Type v} [CommRing B']
variable [Algebra A A'] [Algebra A' B'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A B B'] [IsScalarTower A A' B']
variable [SMulCommClass A' B B']
variable {Ω : Type v} [AddCommGroup Ω] [Module B Ω] [Module A Ω] [IsScalarTower A B Ω]
variable {Ω' : Type v} [AddCommGroup Ω'] [Module B' Ω'] [Module A' Ω']
variable [IsScalarTower A' B' Ω'] [Module B Ω'] [IsScalarTower B B' Ω']
variable {M : Type v} [AddCommGroup M] [Module B M]

/- Remark 60.6.9 (1): compatible quotient maps transport a connection by
scalar extension. -/

/- Remark 60.6.9 (2): scalar extension preserves integrability for compatible
quotient differential calculi. -/

/- Remark 60.6.9 (3): the canonical map of de Rham complexes sends
`m ⊗ η` to `m ⊗ φ(η)`. -/

end
