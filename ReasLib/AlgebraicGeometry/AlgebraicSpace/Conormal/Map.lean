/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.CommRingAdjunction

public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Algebra
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Piece
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Conormal.Functorial
public import ReasLib.AlgebraicGeometry.AlgebraicSpace.Algebra.Underlying
public import ReasLib.RingTheory.Ideal.AssociatedGraded.StageClass

/-!
# Functoriality of total conormal algebras of immersions of algebraic spaces

A commutative square of algebraic spaces whose horizontal arrows are immersions
induces a canonical morphism of quasi-coherent `𝒪_Z`-algebras
`f^* C_{Z'/X',*} ⟶ C_{Z/X,*}`. The domain is the inverse-image-plus-pushout of
`ConormalAlgebra.total i'` along `f`, matching the construction of `total`. The
comparison is assembled from `Ideal.AssociatedGraded.map` after reduction to
closed immersions on `Hom.Conormal.compatibleOpen`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor CategoryTheory.ConcreteCategory Opposite
open AlgebraicGeometry AlgebraicGeometry.AlgebraicSpace
open SheafOfModules.RingedSite

noncomputable section

universe u

namespace AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra

variable {S : Scheme.{u}}

end AlgebraicGeometry.AlgebraicSpace.ConormalAlgebra
