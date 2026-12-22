/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import Mathlib.Algebra.Homology.Linear
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import ReasLib.Algebra.Homology.DifferentialGradedModule.PontryaginDual.Right

/-!
# Representability by the dual regular module

The enriched Hom complex `Hom_A(M, Aᵛ)` is canonically the Pontryagin dual complex `Mᵛ`.
Combining this comparison with the generic shifted-Hom API identifies ordinary morphisms with
cycles and homotopy-category morphisms with homology.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedModule.PontryaginRepresentable

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, v} R}

private theorem castLinearMap_add {M N N' : ModuleCat.{v} R} (h : N = N')
    (f g : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (f + g) =
      ModuleCat.castLinearMap h f + ModuleCat.castLinearMap h g := by
  cases h
  rfl

private theorem castLinearMap_smul {M N N' : ModuleCat.{v} R} (h : N = N')
    (r : R) (f : M →ₗ[R] N) :
    ModuleCat.castLinearMap h (r • f) = r • ModuleCat.castLinearMap h f := by
  cases h
  rfl

end DifferentialGradedModule.PontryaginRepresentable
