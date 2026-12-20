/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Module.Projective
public import ReasLib.LinearAlgebra.LinearMap.EssentialSurjection

/-!
# Projective covers of modules

A projective cover of a module is a surjective linear map from a projective module
such that every submodule mapping onto the codomain is the whole domain.
`LinearMap.IsProjectiveCover` packages projectivity of the domain with essential
surjectivity, and `LinearMap.IsProjectiveCover.of` assembles these two conditions.
-/

@[expose] public section

universe u v w x

/-- A linear map is a projective cover, also called a projective envelope, if its domain is
projective and it is an essential surjection. -/
def LinearMap.IsProjectiveCover
    {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {M : Type w} [AddCommGroup M] [Module R M] (f : P →ₗ[R] M) : Prop :=
  Module.Projective R P ∧ f.IsEssentialSurjection

namespace LinearMap.IsProjectiveCover

/-- Construct a projective cover from projectivity of the domain and essentiality of the
surjection. -/
def of {R : Type u} [Ring R] {P : Type v} [AddCommGroup P] [Module R P]
    {M : Type w} [AddCommGroup M] [Module R M] {f : P →ₗ[R] M}
    (projective : Module.Projective R P) (essentialSurjection : f.IsEssentialSurjection) :
    f.IsProjectiveCover :=
  ⟨projective, essentialSurjection⟩

end LinearMap.IsProjectiveCover
