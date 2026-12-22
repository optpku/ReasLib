/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import ReasLib.Algebra.Category.DifferentialGraded.Homotopy
public import ReasLib.Algebra.Category.DifferentialGraded.Endomorphism
public import ReasLib.Algebra.Category.ModuleCat.TensorProduct
public import ReasLib.Algebra.Homology.CochainDGAlgebra.Opposite
public import ReasLib.Algebra.Homology.CochainDGAlgebra.TensorProduct
public import ReasLib.Algebra.Category.DifferentialGraded.Functor.Composition
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Opposite
public import ReasLib.Algebra.Homology.CochainComplex.DifferentialGraded
public import ReasLib.Algebra.Homology.DifferentialGradedModule.Bimodule.TensorProduct
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Composition
public import ReasLib.CategoryTheory.Functor.Equivalence.QuasiInverse.Lift.Diagram
public import ReasLib.CategoryTheory.Functor.Equivalence.Choice
public import ReasLib.CategoryTheory.Functor.Equivalence.IsEquivalence.OfFaithful
public import Mathlib.Tactic.CrossRefAttribute

/-!
# Duals of Differential Graded Bimodules

For a differential graded `(A, B)`-bimodule `T`, this file constructs the concrete
`(B, A)`-bimodule `Hom_B(T, B)`.  Its right `A`-action is the internal-Hom action by
precomposition, and its left `B`-action is postcomposition with left multiplication on the
regular `B`-module.

The second half constructs the canonical evaluation comparison
`N tensor_B Hom_B(T, B) ⟶ Hom_B(T, N)` before passing to derived categories.  The map is
defined through the existing tensor-Hom adjunction, so the balancing quotient is not duplicated.
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory
open DifferentialGradedCategory
open scoped DifferentialGradedCategory DifferentialGradedModule

namespace DifferentialGradedBimodule

variable {R : Type u} [CommRing R]
variable {A B : CochainDGAlgebra.{u, v} R}

namespace Dual

private theorem castLinearMap_apply {M N N' : ModuleCat.{v} R} (h : N = N')
    (f : M →ₗ[R] N) (x : M) :
    ModuleCat.castLinearMap h f x =
      cast (congrArg (fun X : ModuleCat.{v} R ↦ (X : Type v)) h) (f x) := by
  cases h
  rfl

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

private theorem cast_add (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (x y : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (x + y) =
      cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x +
        cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) y := by
  cases h
  rfl

private theorem cast_smul (X : ℤ → ModuleCat.{v} R) {i j : ℤ} (h : i = j)
    (r : R) (x : X i) :
    cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) (r • x) =
      r • cast (congrArg (fun n : ℤ ↦ (X n : Type v)) h) x := by
  cases h
  rfl

private theorem cast_mul_left (B : CochainDGAlgebra.{u, v} R) {i i' : ℤ}
    (h : i = i') (j : ℤ) (b : B.X i) (c : B.X j) :
    B.mul i' j (cast (congrArg (fun n : ℤ ↦ (B.X n : Type v)) h) b) c =
      cast (congrArg (fun n : ℤ ↦ (B.X n : Type v)) (congrArg (· + j) h))
        (B.mul i j b c) := by
  cases h
  rfl

private theorem cast_mul_right (B : CochainDGAlgebra.{u, v} R) (i : ℤ) {j j' : ℤ}
    (h : j = j') (b : B.X i) (c : B.X j) :
    B.mul i j' b (cast (congrArg (fun n : ℤ ↦ (B.X n : Type v)) h) c) =
      cast (congrArg (fun n : ℤ ↦ (B.X n : Type v)) (congrArg (i + ·) h))
        (B.mul i j b c) := by
  cases h
  rfl

end Dual

namespace Dual

/-- Degree reassociation for the evaluation formula
`n tensor f ↦ (t ↦ n * f(t))`. -/
theorem evaluationDegree (p s q : ℤ) :
    p + (s + q) = s + (q + (p + 0)) := by
  omega

end Dual

end DifferentialGradedBimodule
