/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.LinearAlgebra.Dual.Defs

/-!
# Serre functors

A `SerreFunctor` on a category linear over a field is a linear autoequivalence
`S` equipped with linear isomorphisms identifying `Hom(X, Y)` with the dual
of `Hom(Y, S(X))`. The two naturality laws express compatibility of this
pairing with composition in each object.
-/

@[expose] public section

open CategoryTheory

noncomputable section

universe w v u

namespace CategoryTheory

variable (k : Type w) (T : Type u) [Field k] [Category.{v} T] [Preadditive T] [Linear k T]

/-- A Serre functor on a `k`-linear category consists of a linear autoequivalence together
with a bifunctorial identification of each Hom space with the dual of the corresponding
Hom space into the image under the autoequivalence. -/
structure SerreFunctor where
  /-- The underlying autoequivalence. -/
  toEquivalence : T ≌ T
  /-- The forward functor of the autoequivalence is `k`-linear. -/
  linear : toEquivalence.functor.Linear k
  /-- The linear duality equivalence on Hom spaces. -/
  pairing : ∀ X Y : T,
    (X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ toEquivalence.functor.obj X)
  /-- Naturality of the pairing contravariantly in its first object. -/
  naturality_left : ∀ ⦃X X' Y : T⦄ (f : X' ⟶ X) (g : X ⟶ Y)
      (h : Y ⟶ toEquivalence.functor.obj X'),
    pairing X' Y (f ≫ g) h =
      pairing X Y g (h ≫ toEquivalence.functor.map f)
  /-- Naturality of the pairing covariantly in its second object. -/
  naturality_right : ∀ ⦃X Y Y' : T⦄ (g : X ⟶ Y) (f : Y ⟶ Y')
      (h : Y' ⟶ toEquivalence.functor.obj X),
    pairing X Y' (g ≫ f) h = pairing X Y g (f ≫ h)

namespace SerreFunctor

variable {k T}

/-- Construct a Serre functor from an autoequivalence, a Hom-duality pairing, and its
linearity and naturality laws. -/
def ofEquivalence (S : T ≌ T) (hlinear : S.functor.Linear k)
    (c : ∀ X Y : T, (X ⟶ Y) ≃ₗ[k] Module.Dual k (Y ⟶ S.functor.obj X))
    (hnatural_left : ∀ ⦃X X' Y : T⦄ (f : X' ⟶ X) (g : X ⟶ Y)
      (h : Y ⟶ S.functor.obj X'),
      c X' Y (f ≫ g) h = c X Y g (h ≫ S.functor.map f))
    (hnatural_right : ∀ ⦃X Y Y' : T⦄ (g : X ⟶ Y) (f : Y ⟶ Y')
      (h : Y' ⟶ S.functor.obj X),
      c X Y' (g ≫ f) h = c X Y g (f ≫ h)) : SerreFunctor k T :=
  { toEquivalence := S
    linear := hlinear
    pairing := c
    naturality_left := hnatural_left
    naturality_right := hnatural_right }

end SerreFunctor

end CategoryTheory

end
