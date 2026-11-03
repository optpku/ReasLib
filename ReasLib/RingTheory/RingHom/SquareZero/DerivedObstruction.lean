/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.RingTheory.CotangentComplex.NaiveComparison.Self
public import ReasLib.RingTheory.CotangentComplex.DerivedExt
public import ReasLib.RingTheory.CotangentComplex.Transitivity
public import ReasLib.RingTheory.RingHom.SquareZero.Diagram
public import ReasLib.RingTheory.RingHom.SquareZero.IsoClass
public import ReasLib.RingTheory.Extension.Cotangent.NaiveComplex.BaseChange.Obstruction
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict

/-!
# Derived obstructions for square-zero deformations

A square-zero surjection, an algebra over its quotient and a map on kernels
determine a canonical second-extension class of the cotangent complex.
Its vanishing characterizes solutions; first extensions act on their
isomorphism classes, and zeroth extensions classify compatible automorphisms.
The constructions use module-valued cotangent complexes of commutative rings.
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory DerivedCategory HomologicalComplex ComplexShape CochainComplex
open CategoryTheory.Limits
open Algebra Algebra.Generators Algebra.Extension
open Algebra.CotangentComplex
open CommRingCat.Under.CotangentComplex
open scoped DerivedExt DerivedTensorWithAlgebra NaiveCotangent

namespace RingHom.SquareZeroExtension

variable {A' A : Type u} [CommRing A'] [CommRing A]
variable (π : A' →+* A) [π.IsSquareZeroExtension]
variable (B : Type u) [CommRing B] [Algebra A B]
variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]

-- The public representative formulas unfold this private construction.

-- Public computations and specifications use the private representative construction in this file.

-- Public computations and specifications use the private representative construction in this file.

-- The public representative formulas unfold this private construction.

-- Public computations and specifications use the private representative construction in this file.

section Identity

variable {A' A B N : Type u} [CommRing A'] [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
variable {π : A' →+* A} [π.IsSquareZeroExtension]
variable {c : KernelModule π →ₗ[A] N}

end Identity

variable (c : KernelModule π →ₗ[A] N)

end SquareZeroExtension

end RingHom
