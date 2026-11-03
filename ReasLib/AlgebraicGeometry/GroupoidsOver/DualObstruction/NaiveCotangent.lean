/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Differentials.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.Surjective
public import ReasLib.AlgebraicGeometry.GroupoidsOver.Lifts
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.SquareZeroComparison
public import ReasLib.AlgebraicGeometry.Deformation.SquareZero
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation.FixedObject

/-!
# Naive cotangent evaluations of dual obstruction classes

Evaluation of a class in `H¹(K ⊗^L NL{A⁄Λ})` along `NL{A⁄Λ} ⟶ I⟦1⟧` and
along `NL{A⁄Λ} ⟶ Ω{A⁄Λ}`, together with the connecting map of a short exact
sequence of kernels and compatibility of obstruction classes with its connecting map.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open HomologicalComplex ComplexShape AlgebraicGeometry.Deformation
open CategoryTheory.Pretriangulated
open MvPolynomial
open scoped NaiveCotangent

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidsOver

section HomologyTensorDerived

variable {A : Type u} [CommRing A]

end HomologyTensorDerived

variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

namespace DeformationSituation

end DeformationSituation

namespace DualObstruction

end DualObstruction

end AlgebraicGeometry.GroupoidsOver
