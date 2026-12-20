/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.AlgebraicTopology.DoldKan.Equivalence
public import Mathlib.AlgebraicTopology.SimplicialObject.Op
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.CrossRefAttribute

/-!
# The lower-face normalized Moore complex

Reversing the simplex indexing turns Mathlib's normalized Moore complex into the convention whose
degree-`n` object is the intersection of the kernels of `d₀, ..., dₙ₋₁`. This file owns that chain
complex as a functor and equivalence, together with its subobject and differential coordinates.

@stack 017V
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicTopology
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.Abelian.DoldKan.N

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The lower-face normalized Moore complex, obtained by reversing simplex indices before
applying Mathlib's normalized Moore functor. -/
@[stacks 017V "lower-face normalized Moore functor"]
noncomputable abbrev lowerFace :
    SimplicialObject A ⥤ ChainComplex A ℕ :=
  _root_.SimplicialObject.opFunctor ⋙ N

/-- The Dold--Kan equivalence in the lower-face normalization convention. -/
@[stacks 017W "lower-face Dold--Kan equivalence"]
noncomputable def lowerFace.equivalence :
    SimplicialObject A ≌ ChainComplex A ℕ :=
  _root_.SimplicialObject.opEquivalence.trans Abelian.DoldKan.equivalence

end CategoryTheory.Abelian.DoldKan.N

namespace CategoryTheory.SimplicialObject

variable {A : Type u} [Category.{v} A] [Abelian A]

/-- The intersection of the kernels of the lower face maps in degree `n`. It is the normalized
Moore subobject after reversing the simplex indexing. -/
@[stacks 017U "lower-face normalized Moore subobject",
  stacks 017V "lower-face normalized Moore subobject"]
def normalizedMoore.lowerFace.subobject (U : SimplicialObject A) (n : ℕ) :
    Subobject (U.obj (op ⦋n⦌)) :=
  NormalizedMooreComplex.objX (_root_.SimplicialObject.opFunctor.obj U) n

namespace normalizedMoore.lowerFace.subobject

/-- The map between lower-face normalized Moore subobjects induced by a simplicial morphism. -/
@[stacks 017U "functorial lower-face normalized Moore map",
  stacks 017V "functorial lower-face normalized Moore map"]
def map {U V : SimplicialObject A} (f : U ⟶ V) (n : ℕ) :
    (normalizedMoore.lowerFace.subobject U n : A) ⟶
      (normalizedMoore.lowerFace.subobject V n : A) :=
  ((Abelian.DoldKan.N.lowerFace (A := A)).map f).f n

namespace map

end map

end normalizedMoore.lowerFace.subobject

namespace normalizedMoore.lowerFace

/-- The lower-face normalized differential is the last face map restricted to consecutive
normalized subobjects. -/
@[stacks 017X "restricted last-face morphism"]
def lastFace (U : SimplicialObject A) (m : ℕ) :
    (subobject U (m + 1) : A) ⟶ (subobject U m : A) :=
  ((Abelian.DoldKan.N.lowerFace (A := A)).obj U).d (m + 1) m

end normalizedMoore.lowerFace

end CategoryTheory.SimplicialObject

namespace CategoryTheory.Abelian.DoldKan.N.lowerFace

variable {A : Type u} [Category.{v} A] [Abelian A]

end CategoryTheory.Abelian.DoldKan.N.lowerFace
