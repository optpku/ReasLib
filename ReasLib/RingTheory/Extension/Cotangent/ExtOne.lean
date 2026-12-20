/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Extension.Generators
public import Mathlib.LinearAlgebra.Quotient.Basic

/-!
# The first extension group of the naive cotangent complex

The self-presentation of an algebra gives the explicit cokernel model used for
first extension classes of its naive cotangent complex.
-/

@[expose] public section

noncomputable section

universe u

open Algebra Algebra.Generators Algebra.Extension

namespace RingHom.SquareZeroExtension

variable (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

/-- The cokernel model for Ext¹ of the naive cotangent complex. -/
abbrev extOneNaiveCotangent : Type u :=
  let P := (Generators.self A B).toExtension
  (P.Cotangent →ₗ[B] N) ⧸ LinearMap.range (LinearMap.lcomp B N P.cotangentComplex)

/-- The quotient class of a linear map from the conormal module. -/
def extOneNaiveCotangent_mk
    (f : (Generators.self A B).toExtension.Cotangent →ₗ[B] N) :
    extOneNaiveCotangent A B N :=
  Submodule.Quotient.mk f

/-! Presentation-level models for the first extension group. -/

variable {A B N : Type u} [CommRing A] [CommRing B] [Algebra A B]
variable [AddCommGroup N] [Module B N]

/-- Ext¹ of the naive cotangent complex associated to a polynomial presentation. -/
abbrev extOneOf {ι : Type u} (G : Algebra.Generators A B ι) (N : Type u)
    [AddCommGroup N] [Module B N] : Type u :=
  (G.toExtension.Cotangent →ₗ[B] N) ⧸
    LinearMap.range (LinearMap.lcomp B N G.toExtension.cotangentComplex)

/-- The quotient class of a map from the conormal module. -/
def extOneOf_mk {ι : Type u} (G : Algebra.Generators A B ι) (N : Type u)
    [AddCommGroup N] [Module B N]
    (f : G.toExtension.Cotangent →ₗ[B] N) : extOneOf G N :=
  Submodule.Quotient.mk f

end RingHom.SquareZeroExtension

namespace Algebra

/-- First-order algebra extension classes, modeled by the first cotangent cokernel. -/
abbrev Exal (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module B N] : Type u :=
  RingHom.SquareZeroExtension.extOneNaiveCotangent A B N

/-- The extension class represented by a linear map from the conormal module. -/
abbrev Exal.mk (A B N : Type u) [CommRing A] [CommRing B] [Algebra A B]
    [AddCommGroup N] [Module B N]
    (f : (Generators.self A B).toExtension.Cotangent →ₗ[B] N) : Exal A B N :=
  RingHom.SquareZeroExtension.extOneNaiveCotangent_mk A B N f

end Algebra
