/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.Algebra.Homology.Linear
public import ReasLib.Algebra.Homology.DifferentialGradedAlgebra
public import ReasLib.Algebra.Category.ModuleCat.Transport
public import ReasLib.Algebra.Category.DifferentialGraded.Functor
public import Mathlib.Algebra.Category.ModuleCat.Ulift

/-!
# Universe Lifts of Differential Graded Modules

This file lifts only the carrier modules of a differential graded module while keeping its
coefficient DGA fixed. The construction is the shared universe-management owner for APIs whose
mathematical inputs live in independent carrier universes.
-/

@[expose] public section

noncomputable section

universe u v w l

open CategoryTheory ComplexShape DifferentialGradedCategory
open scoped DifferentialGradedCategory

namespace DifferentialGradedModule

variable {R : Type u} [CommRing R]
variable {A : CochainDGAlgebra.{u, w} R}
variable {X Z : ModuleCat.{v} R} {Y : ModuleCat.{w} R}

private theorem ulift_cast {α β : Type v} (h : α = β)
    (h' : ULift.{l} α = ULift.{l} β) (x : α) :
    cast h' (ULift.up x) = ULift.up (cast h x) := by
  cases h
  rfl

private theorem ulift_castLinearMap {X Y Z : ModuleCat.{v} R} (h : Y = Z)
    (h' : (ModuleCat.uliftFunctor.{l} R).obj Y = (ModuleCat.uliftFunctor.{l} R).obj Z)
    (f : X →ₗ[R] Y) (x : ULift.{l} X) :
    ModuleCat.castLinearMap h'
        (((ModuleCat.uliftFunctor.{l} R).map (ModuleCat.ofHom f)).hom) x =
      ULift.up (ModuleCat.castLinearMap h f x.down) := by
  cases h
  rfl

/-- Lift the module input and output of a curried linear action while keeping its scalar input
unchanged. -/
@[stacks 09JI "universe lift of a graded module action"]
def uliftSmul (f : X →ₗ[R] Y →ₗ[R] Z) :
    ULift.{l} X →ₗ[R] Y →ₗ[R] ULift.{l} Z :=
  (ULift.moduleEquiv (R := R) (M := X)).symm.arrowCongr
    ((LinearEquiv.refl R Y).arrowCongr
      (ULift.moduleEquiv (R := R) (M := Z)).symm) f

/-- A lifted module-input curried map evaluates by lowering its first input and raising the
output. -/
@[simp, stacks 09JI "evaluation of a lifted graded module action"]
theorem uliftSmul_apply (f : X →ₗ[R] Y →ₗ[R] Z) (x : ULift.{l} X) (y : Y) :
    uliftSmul.{u, v, w, l} f x y = ULift.up (f x.down y) := rfl

/-- Lift the second input and output of a curried linear action while keeping its first input
unchanged. -/
@[stacks 09JI "right-input universe lift of a graded module action"]
def uliftRightSmul {X : ModuleCat.{v} R} {Y Z : ModuleCat.{w} R}
    (f : X →ₗ[R] Y →ₗ[R] Z) :
    X →ₗ[R] ULift.{l} Y →ₗ[R] ULift.{l} Z :=
  (LinearEquiv.refl R X).arrowCongr
    ((ULift.moduleEquiv (R := R) (M := Y)).symm.arrowCongr
      (ULift.moduleEquiv (R := R) (M := Z)).symm) f

/-- A right-input lifted curried map evaluates by lowering its second input and raising the output. -/
@[simp, stacks 09JI "evaluation of a right-input lifted graded map"]
theorem uliftRightSmul_apply {X : ModuleCat.{v} R} {Y Z : ModuleCat.{w} R}
    (f : X →ₗ[R] Y →ₗ[R] Z) (x : X) (y : ULift.{l} Y) :
    uliftRightSmul.{u, v, w, l} f x y = ULift.up (f x y.down) := rfl

/-- Universe lift of a cochain complex of modules. -/
@[stacks 09JI "universe lift of a cochain complex"]
abbrev uliftComplex (K : CochainComplex (ModuleCat.{v} R) ℤ) :
    CochainComplex (ModuleCat.{max v l} R) ℤ :=
  ((ModuleCat.uliftFunctor.{l} R).mapHomologicalComplex (up ℤ)).obj K

/-- Degreewise carrier of a universe-lifted cochain complex. -/
@[simp, stacks 09JI "degreewise carrier of a lifted cochain complex"]
theorem uliftComplex_X (K : CochainComplex (ModuleCat.{v} R) ℤ) (n : ℤ) :
    (uliftComplex.{u, v, l} K).X n =
      (ModuleCat.uliftFunctor.{l} R).obj (K.X n) := rfl

/-- Differential of a universe-lifted cochain complex. -/
@[simp, stacks 09JI "differential of a lifted cochain complex"]
theorem uliftComplex_d (K : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ) :
    (uliftComplex.{u, v, l} K).d i j =
      (ModuleCat.uliftFunctor.{l} R).map (K.d i j) := rfl

end DifferentialGradedModule
