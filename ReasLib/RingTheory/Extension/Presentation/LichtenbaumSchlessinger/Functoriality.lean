/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Group.Finsupp
public import Mathlib.Algebra.Homology.Additive
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.LinearAlgebra.BilinearMap
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.CategoryTheory.CommSq
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Construction
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.AlgebraicTopology.AlternatingFaceMapComplex
public import ReasLib.Algebra.Category.CommRingCat.PolynomialResolution.Functoriality
public import ReasLib.RingTheory.Extension.Presentation.LichtenbaumSchlessinger
public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Explicit

/-!
# Functoriality of Lichtenbaum–Schlessinger complexes

A commutative square of algebras together with a factorization hom of polynomial
presentations, with relation indices extended along `σ ⊕ τ`, induces a cochain map
of Lichtenbaum–Schlessinger complexes after extension of scalars along `B → B'`.
-/

@[expose] public section

open CategoryTheory
open HomologicalComplex
open Algebra.Presentation
open scoped TensorProduct ChangeOfRings

noncomputable section

universe u

namespace Algebra.Presentation.LichtenbaumSchlessinger

variable {A B A' B' ι ι' σ τ : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A' B'] [Algebra A A'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A A' B'] [IsScalarTower A B B']

/-- Coefficientwise application of a factorization hom, followed by the coproduct
inclusion of relation indices, as a map `F →+ F'`. -/
def mapFree (P : Presentation A B ι σ) (P' : Presentation A' B' ι' (σ ⊕ τ))
    (f : P.toExtension.Hom P'.toExtension) : free P →+ free P' :=
  (Finsupp.mapDomain.addMonoidHom Sum.inl).comp
    (Finsupp.mapRange.addMonoidHom f.toRingHom.toAddMonoidHom)

end Algebra.Presentation.LichtenbaumSchlessinger

namespace Algebra.Presentation.LichtenbaumSchlessinger

variable {A B A' B' ι ι' σ τ : Type u}
variable [CommRing A] [CommRing B] [CommRing A'] [CommRing B']
variable [Algebra A B] [Algebra A' B'] [Algebra A A'] [Algebra B B'] [Algebra A B']
variable [IsScalarTower A A' B'] [IsScalarTower A B B']

end Algebra.Presentation.LichtenbaumSchlessinger
