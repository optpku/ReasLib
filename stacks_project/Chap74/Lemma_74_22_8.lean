/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.DescentData.FamilyPullback
import StacksCheckRecall

open AlgebraicGeometry CategoryTheory

universe u v w

variable {S : Scheme.{u}} {X X' : AlgebraicSpace S}
variable {I : Type v} {I' : Type w}
variable {Xᵢ : I → AlgebraicSpace S} {X'ᵢ : I' → AlgebraicSpace S}
variable {f : ∀ i, Xᵢ i ⟶ X} {f' : ∀ i, X'ᵢ i ⟶ X'}
variable {g : X' ⟶ X}

/- Lemma 74.22.8 (1): a morphism of fixed-target families pulls a descent datum back
componentwise along the maps `gᵢ`, with transition maps `(gᵢ × gⱼ)* φ`. -/

/- Lemma 74.22.8 (2): componentwise pullback defines a functor between the categories of
descent data relative to the two families. -/

/- Lemma 74.22.8 (3): two morphisms of families over the same base map induce canonically
isomorphic pullback functors on descent data. -/

variable {I I' : Type v} [Small.{u} I] [Small.{u} I']
variable {Xᵢ : I → AlgebraicSpace S} {X'ᵢ : I' → AlgebraicSpace S}
variable {f : ∀ i, Xᵢ i ⟶ X} {f' : ∀ i, X'ᵢ i ⟶ X'}
variable (α : I' → I) (gᵢ : ∀ i, X'ᵢ i ⟶ Xᵢ (α i))
variable (comm : ∀ i, gᵢ i ≫ f (α i) = f' i ≫ g)

/- Lemma 74.22.8 (4): via the coproduct equivalences, family pullback agrees with
singleton-family pullback along the induced map of coproducts. -/

