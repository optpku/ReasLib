/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Category.CommRingCat.Under.FreeAlgebra
public import ReasLib.Algebra.Category.CommRingCat.Under.Module
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Pointwise
public import ReasLib.AlgebraicTopology.SimplicialObject.Augmented.Composition.Whiskering
public import ReasLib.CategoryTheory.Endofunctor.ComonadResolution.Construction

/-!
# Polynomial-resolution construction

This leaf owns the free-algebra adjunction, its comonad resolution, the evaluated and forgotten
views, and the source-facing face and degeneracy maps. It does not import contraction or chain
complex consequences.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Functor
open CategoryTheory.SimplicialObject
open Opposite
open Under
open scoped CategoryTheory.IteratedEndofunctor Simplicial

universe u

namespace CategoryTheory.CommRingCat.Under.PolynomialResolution

variable (A : CommRingCat.{u})

/-- The free `A`-algebra adjunction, represented in Mathlib by `Under A`. -/
@[stacks 09CB "free algebra adjunction"]
noncomputable abbrev adjunction := CommRingCat.Under.FreeAlgebra.adjunction A

/-- The comonad on `Under A` induced by the polynomial-algebra adjunction. -/
@[stacks 09CB "polynomial algebra comonad"]
noncomputable abbrev comonad : Comonad (Under A) := (adjunction A).toComonad

/-- The endofunctor whose positive iterates form the polynomial-algebra resolution. -/
@[stacks 09CB "polynomial resolution endofunctor"]
noncomputable abbrev functor : Under A ⥤ Under A :=
  CommRingCat.Under.FreeAlgebra.comonadFunctor A

namespace underlying

end underlying

/-- The counit of the polynomial-algebra comonad. -/
@[stacks 09CB "polynomial algebra counit"]
noncomputable abbrev counit : (functor A) ⟶ 𝟭 (Under A) := (comonad A).ε

/-- The comultiplication of the polynomial-algebra comonad. -/
@[stacks 09CB "polynomial algebra comultiplication"]
noncomputable abbrev comultiplication : functor A ⟶ functor A ⋙ functor A := (comonad A).δ

/-- The `n`-th iterated face map of the polynomial-algebra resolution. -/
@[stacks 09CB "polynomial algebra resolution face maps"]
noncomputable abbrev face (n : ℕ) (j : Fin (n + 2)) :
    IteratedEndofunctor.obj (functor A) (n + 1) ⟶
      IteratedEndofunctor.obj (functor A) n :=
  IteratedEndofunctor.face (counit A) n j

/-- The `n`-th iterated degeneracy map of the polynomial-algebra resolution. -/
@[stacks 09CB "polynomial algebra resolution degeneracy maps"]
noncomputable abbrev degeneracy (n : ℕ) (j : Fin (n + 1)) :
    IteratedEndofunctor.obj (functor A) n ⟶
      IteratedEndofunctor.obj (functor A) (n + 1) :=
  IteratedEndofunctor.degeneracy (comultiplication A) n j

end CategoryTheory.CommRingCat.Under.PolynomialResolution
