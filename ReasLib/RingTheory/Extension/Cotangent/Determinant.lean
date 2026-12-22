/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.ExteriorPower.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import ReasLib.RingTheory.CompleteIntersection.RelativeGlobal.Basic
public import ReasLib.RingTheory.Extension.Presentation.Localization
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex
public import ReasLib.RingTheory.Extension.Presentation.Jacobian

@[expose] public section

/-!
# Coordinate generators for cotangent determinant lines

For a square polynomial presentation, this file records the ordered exterior
wedges determined by its equations and variables. A chosen relation-class
basis then identifies the coordinate determinant line with the base ring.
-/

noncomputable section

universe u v

namespace Algebra.Presentation.CotangentDeterminant

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]
variable {n : ℕ}

/-- The ordered top exterior product of a chosen basis of the conormal module. -/
def relationWedge (P : Presentation A B (Fin n) (Fin n))
    (b : Module.Basis (Fin n) B P.toExtension.Cotangent) :
    ⋀[B]^n P.toExtension.Cotangent :=
  exteriorPower.ιMulti B n b

/-- The ordered top exterior product of the coordinate differentials of a presentation. -/
def differentialWedge (P : Presentation A B (Fin n) (Fin n)) :
    ⋀[B]^n P.toExtension.CotangentSpace :=
  exteriorPower.ιMulti B n P.toGenerators.cotangentSpaceBasis

/-- The generator of the coordinate determinant line determined by a relation basis. -/
def generator (P : Presentation A B (Fin n) (Fin n))
    (b : Module.Basis (Fin n) B P.toExtension.Cotangent) :
    (⋀[B]^n P.toExtension.Cotangent) →ₗ[B]
      ⋀[B]^n P.toExtension.CotangentSpace :=
  LinearMap.smulRight
    (exteriorPower.alternatingMapLinearEquiv b.det)
    (differentialWedge P)

/-- The top exterior-power map induced by the presentation cotangent differential. -/
def canonicalSection (P : Presentation A B (Fin n) (Fin n)) :
    (⋀[B]^n P.toExtension.Cotangent) →ₗ[B]
      ⋀[B]^n P.toExtension.CotangentSpace :=
  exteriorPower.map n P.toExtension.cotangentComplex

end Algebra.Presentation.CotangentDeterminant
