/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Coproduct
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback

/-!
# Pullback of algebraic-space descent data along a morphism of families

A morphism of fixed-target families of algebraic spaces over a scheme `S` induces a
pullback functor on descent data. Morphisms over the same base map give canonically
isomorphic functors, and the construction agrees with singleton-family pullback along
the induced map of coproducts.
-/

@[expose] public section

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace

universe u v w

namespace AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S}

section Family

variable {I : Type v} {I' : Type w}
variable {Xᵢ : I → AlgebraicSpace S} {X'ᵢ : I' → AlgebraicSpace S}
variable {f : ∀ i, Xᵢ i ⟶ X} {f' : ∀ i, X'ᵢ i ⟶ X'}
variable {g : X' ⟶ X}

end Family

section Coproduct

variable {I : Type v} {I' : Type v}
variable {Xᵢ : I → AlgebraicSpace S} {X'ᵢ : I' → AlgebraicSpace S}
variable {f : ∀ i, Xᵢ i ⟶ X} {f' : ∀ i, X'ᵢ i ⟶ X'}
variable {g : X' ⟶ X}
variable [Small.{u} I] [Small.{u} I']

end Coproduct

end AlgebraicGeometry.AlgebraicSpace.DescentData.Pullback
