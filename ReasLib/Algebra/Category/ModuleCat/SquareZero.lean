/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Modules with a square-zero endomorphism

A module with a square-zero endomorphism is modeled by Mathlib's `HomologicalComplex` for the
reflexive shape on `PUnit`. This file provides the constructor, projection, and morphism API for
that model independently of any particular algebra presenting the endomorphism.

`CategoryTheory.DifferentialObject` instead models a shifted differential
`d : X ⟶ X⟦1⟧`. Using it for an ordinary endomorphism would require choosing an auxiliary
`HasShift (ModuleCat R) (ZMod 1)` instance. The singleton complex records the same mathematics
without adding shift data or making this API depend on a global instance choice.
-/

universe u v

open CategoryTheory

namespace ModuleCat

/-- The category of `R`-modules equipped with a square-zero endomorphism, modeled as
homological complexes for the reflexive shape on a singleton. -/
@[stacks 05CS "square-zero module category"]
abbrev SquareZero.{w, x} (R : Type x) [Ring R] :=
  HomologicalComplex (ModuleCat.{w} R) (ComplexShape.refl PUnit.{1})

namespace SquareZero

variable {R : Type u} [Ring R]

/-- The module carrying a square-zero endomorphism. -/
@[stacks 05CS "square-zero module carrier"]
abbrev carrier (K : ModuleCat.SquareZero.{v} R) : ModuleCat.{v} R :=
  K.X PUnit.unit

/-- The square-zero endomorphism carried by a singleton reflexive complex. -/
@[stacks 05CS "square-zero endomorphism"]
def d (K : ModuleCat.SquareZero.{v} R) : K.carrier ⟶ K.carrier :=
  HomologicalComplex.d K PUnit.unit PUnit.unit

/-- A component map transported from the unique component of each square-zero module. -/
def homMkApp {K L : ModuleCat.SquareZero.{v} R}
    (f : K.carrier ⟶ L.carrier) (i : PUnit.{1}) : K.X i ⟶ L.X i :=
  (K.XIsoOfEq (Subsingleton.elim i PUnit.unit)).hom ≫ f ≫
    (L.XIsoOfEq (Subsingleton.elim PUnit.unit i)).hom

/-- The unique component of a morphism of square-zero modules. -/
@[stacks 05CS "square-zero morphism component"]
def component {K L : ModuleCat.SquareZero.{v} R} (f : K ⟶ L) :
    K.carrier ⟶ L.carrier :=
  f.f PUnit.unit

end SquareZero

end ModuleCat
