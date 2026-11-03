/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Torsor.Defs
public import ReasLib.RingTheory.RingHom.SquareZero.Translate

/-!
# Isomorphism classes of solutions of a fixed square-zero diagram

Two solutions of a fixed square-zero deformation problem are isomorphic when a
fitting map exists for the identity connecting diagram. Their classes form a
principal homogeneous space under the naive cotangent Ext¹ group
`extOneNaiveCotangent`, via pushout translation.
-/

@[expose] public section

noncomputable section

universe u

open Algebra Algebra.Generators Algebra.Extension
open MvPolynomial

namespace RingHom.SquareZeroExtension

variable {A' A B N : Type u} [CommRing A'] [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N] [Module A N] [IsScalarTower A B N]
variable {π : A' →+* A} [π.IsSquareZeroExtension]
variable {c : KernelModule π →ₗ[A] N}

end SquareZeroExtension

end RingHom
