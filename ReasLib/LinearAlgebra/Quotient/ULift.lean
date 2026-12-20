/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.RingTheory.Ideal.Quotient.ULift

@[expose] public section

/-!
# Universe lifts of quotients by ideal multiples

This leaf packages the quotient-module comparison induced by `ULift.moduleEquiv`
and the corresponding flatness transport.  It keeps the equivalence concrete,
so consumers do not choose it through a `Nonempty` witness.
-/

universe u v w

namespace Ideal

variable {A : Type u} [CommRing A]
variable {M : Type v} [AddCommGroup M] [Module A M]

/-- The `ULift` module equivalence maps the quotient denominator `J • ⊤` onto the corresponding
denominator of the original module. -/
theorem map_uliftModuleEquiv_smul_top (J : Ideal A) :
    Submodule.map (ULift.moduleEquiv : ULift.{u} M ≃ₗ[A] M).toLinearMap
        (J • (⊤ : Submodule A (ULift.{u} M))) =
      J • (⊤ : Submodule A M) := by
  simpa [Submodule.map_smul'']

/-- Quotienting `ULift M` by `J • ⊤` is canonically equivalent, over `A ⧸ J`, to quotienting
`M` by the same ideal multiple. -/
@[stacks 051I]
noncomputable def uliftModuleQuotientEquiv (J : Ideal A) :
    (ULift.{u} M ⧸ (J • (⊤ : Submodule A (ULift.{u} M)))) ≃ₗ[A ⧸ J]
      M ⧸ (J • (⊤ : Submodule A M)) :=
  (Submodule.Quotient.equiv
    (J • (⊤ : Submodule A (ULift.{u} M)))
    (J • (⊤ : Submodule A M))
    (ULift.moduleEquiv : ULift.{u} M ≃ₗ[A] M)
    (map_uliftModuleEquiv_smul_top J)).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective

end Ideal

namespace Module.Flat

variable {A : Type u} [CommRing A]
variable {M : Type w} [AddCommGroup M] [Module A M]

end Module.Flat
