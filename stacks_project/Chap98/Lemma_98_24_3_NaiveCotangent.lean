/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.DerivedCategory.SingleTriangle
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.Single
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.Derived
public import ReasLib.RingTheory.Extension.Cotangent.Surjective
public import stacks_project.Chap98.Lemma_98_21_1
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import stacks_project.Chap98.Lemma_98_23_2_Comparison
public import stacks_project.Chap98.Remark_98_21_5_Thickening
public import stacks_project.Chap98.Remark_98_21_8_Canonical_element_Lift
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction
public import ReasLib.AlgebraicGeometry.GroupoidsOver.DeformationSituation.FixedObject
public import stacks_project.Chap98.Situation_98_24_2_DualObstruction

public import ReasLib.AlgebraicGeometry.GroupoidsOver.DualObstruction.NaiveCotangent

/-!
# Naive cotangent evaluations of dual obstruction classes

Typed compatibility checks for cotangent evaluation, lift restriction, and
connecting compatibility. The source imports retain the canonical-element and
fibre accessors used by downstream source statements.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry Functor
open HomologicalComplex ComplexShape AlgebraicGeometry.Deformation
open CategoryTheory.Pretriangulated
open MvPolynomial AlgebraicGeometry.GroupoidsOver
open scoped NaiveCotangent

noncomputable section

universe u

variable {A : Type u} [CommRing A]
variable {S : Scheme.{u}} [IsLocallyNoetherian S]
variable {X : GroupoidsOver S} 

/- Situation 98.24.2: cotangent evaluation and connecting compatibility. -/

