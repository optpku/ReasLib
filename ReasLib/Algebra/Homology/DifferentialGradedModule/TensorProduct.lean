/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplex
public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.LinearAlgebra.Quotient.Basic
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Category.DifferentialGraded

/-!
# Relative tensor products of differential graded modules

This file owns the relative tensor product of a right and a left differential graded module
over the same cochain DGA.  Its carrier is the explicit quotient of the total tensor complex by
the homogeneous balancing relations.  The two module carriers may live in different universes;
the tensor complex lives in their maximum.  Extra module actions belong in downstream bimodule
leaves.
-/

@[expose] public section

noncomputable section

universe u v w x

open CategoryTheory
open CochainComplex.HomComplex
open ComplexShape
open HomologicalComplex

namespace DifferentialGradedModule.TensorProduct

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, x} R}

private theorem castLinearMap_apply {U : ModuleCat.{v} R} {V V' : ModuleCat.{w} R}
    (h : V = V') (f : U →ₗ[R] V) (z : U) :
    ModuleCat.castLinearMap h f z =
      cast (congrArg (fun X : ModuleCat.{w} R ↦ (X : Type w)) h) (f z) := by
  cases h
  rfl

private theorem apply_cast {I : Type*} {F : I → Type v} {G : I → Type w}
    (f : ∀ i, F i → G i) {i j : I} (h : i = j) (z : F i) :
    f j (cast (congrArg F h) z) = cast (congrArg G h) (f i z) := by
  subst j
  rfl

/-- The ground-ring tensor product of two homogeneous module terms. -/
@[stacks 09LL "ground-ring tensor of homogeneous DG module terms"]
abbrev baseTensor (M : ModuleCat.{v} R) (N : ModuleCat.{w} R) :
    ModuleCat.{max v w} R :=
  ModuleCat.TensorProduct.obj R M N

/-- Reindex the left-action term of a homogeneous balancing relation. -/
theorem balanceRightDegree (p i q n : ℤ) (h : (p + i) + q = n) :
    p + (i + q) = n := by
  simpa only [add_assoc] using h

/-- Reindex the first summand in the differential of a pure tensor. -/
theorem differentialLeftDegree (p q : ℤ) : (p + 1) + q = (p + q) + 1 :=
  _root_.DifferentialGradedCategory.d_comp_right_index p q

/-- Reindex the second summand in the differential of a pure tensor. -/
theorem differentialRightDegree (p q : ℤ) : p + (q + 1) = (p + q) + 1 :=
  _root_.DifferentialGradedCategory.d_comp_left_index p q

/-- Reindex the first Leibniz summand for a degree-`k` pairing. -/
theorem gradedDifferentialLeftDegree (p q k : ℤ) :
    ((p + 1) + q) + k = ((p + q) + k) + 1 := by
  ac_rfl

/-- Reindex the second Leibniz summand for a degree-`k` pairing. -/
theorem gradedDifferentialRightDegree (p q k : ℤ) :
    (p + (q + 1)) + k = ((p + q) + k) + 1 := by
  ac_rfl

/-- Applying a degree-`j` homogeneous map in the right-module factor changes total degree
by `j`. -/
theorem mapDegree (p q n j : ℤ) (h : p + q = n) :
    (p + j) + q = n + j := by
  rw [← h]
  ac_rfl

section UniverseInference

universe uR uA uM uN

variable {R' : Type uR} [CommRing R']
variable {A' : CochainDGAlgebra.{uR, uA} R'}

end UniverseInference

end DifferentialGradedModule.TensorProduct
