/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.CategoryTheory.Comma.Arrow
public import ReasLib.AlgebraicGeometry.Scheme.FiniteEtale.Colimits

/-!
# Finite étale arrows over a base scheme

The category of finite étale morphisms in `Over S` and its target projection.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.FiniteEtale

/-- The category of finite étale morphisms of schemes over `S`. An object is a
finite étale morphism `Y ⟶ X` in `Over S`; a morphism is a commutative square
in `Over S`. -/
abbrev Covers (S : Scheme.{u}) :=
  (finiteEtaleMorphism.inverseImage (Over.forget S)).Arrow ⊤ ⊤

/-- Package a finite étale morphism of `S`-schemes as an object of `Covers S`. -/
def mk {S : Scheme.{u}} {Y X : Over S} (f : Y ⟶ X)
    (hf : finiteEtaleMorphism f.left) : Covers S :=
  MorphismProperty.Arrow.mk f hf

/-- The forgetful functor from finite étale arrows over `S` to `Arrow (Over S)`. -/
abbrev toArrow (S : Scheme.{u}) : Covers S ⥤ CategoryTheory.Arrow (Over S) :=
  MorphismProperty.Arrow.forget _ ⊤ ⊤

/-- The target projection sending a finite étale morphism `Y ⟶ X` over `S` to `X`. -/
abbrev p (S : Scheme.{u}) : Covers S ⥤ Over S :=
  toArrow S ⋙ CategoryTheory.Arrow.rightFunc

end AlgebraicGeometry.Scheme.FiniteEtale
