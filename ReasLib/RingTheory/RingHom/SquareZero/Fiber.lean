/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Logic.Equiv.Basic
public import ReasLib.RingTheory.RingHom.SquareZero.Functoriality

/-!
# Fibres of square-zero extension classification

The classes of solutions inducing a prescribed map on kernels form the fibre of
restriction on naive cotangent Ext¹ over the coefficient image of the
tautological extension class.
-/

@[expose] public section

noncomputable section

universe u

namespace RingHom.SquareZeroExtension

variable {A' A : Type u} [CommRing A'] [CommRing A]
variable (π : A' →+* A) [π.IsSquareZeroExtension]

/-- The A'-algebra structure on A with structure map π. -/
abbrev algebraOfSquareZero : Algebra A' A :=
  π.toAlgebra

/-- Restriction of scalars of an A-module along π. -/
abbrev moduleRestrictScalars (N : Type u) [AddCommGroup N] [Module A N] : Module A' N :=
  Module.compHom N π

variable (B : Type u) [CommRing B] [Algebra A B]

/-- The A'-algebra structure on B with structure map (algebraMap A B).comp π. -/
abbrev algebraCompOfSquareZero : Algebra A' B :=
  ((algebraMap A B).comp π).toAlgebra

variable {N : Type u} [AddCommGroup N] [Module B N] [Module A N]

variable [IsScalarTower A B N]
variable (c : KernelModule π →ₗ[A] N)

end RingHom.SquareZeroExtension
