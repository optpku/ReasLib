/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomotopyCategory.KProjective
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.Nilpotent.Defs
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Additive
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleEmbedding
public import ReasLib.RingTheory.Algebra.TensorProduct.RightAlgebra

/-!
# Flat module lifts versus bounded-above derived lifts

Over a nilpotent ring quotient, relative flat module liftability is equivalent to
bounded-above derived liftability after a flat algebra base change.
-/

@[expose] public section

open CategoryTheory
open scoped TensorProduct Algebra.TensorProduct.Right

universe u

namespace CategoryTheory.ModuleCat.NilpotentLift

/-- Existence of an `A'`-flat `P'`-module `M'` with
`(ModuleCat.extendScalars (algebraMap P' P)).obj M'` isomorphic to `M`. -/
def existsFlatLift (A' : Type u) [CommRing A'] (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P] [Algebra A' P']
    (M : ModuleCat.{u} P) : Prop :=
  ∃ M' : ModuleCat.{u} P',
    Module.Flat A' ((ModuleCat.restrictScalars (algebraMap A' P')).obj M') ∧
      IsIsomorphic ((ModuleCat.extendScalars (algebraMap P' P)).obj M') M

/-- Existence of a bounded-above complex of projective `P'`-modules whose termwise
extension of scalars to `P` represents the degree-zero derived object of `M`. -/
def existsBoundedAboveDerivedLift (P' : Type u) {P : Type u}
    [CommRing P'] [CommRing P] [Algebra P' P]
    (M : ModuleCat.{u} P) : Prop :=
  ∃ complex : CochainComplex (ModuleCat.{u} P') ℤ, ∃ upperBound : ℤ,
    complex.IsStrictlyLE upperBound ∧
      (∀ degree : ℤ, Projective (complex.X degree)) ∧
        IsIsomorphic
          (DerivedCategory.Q.obj
            (((ModuleCat.extendScalars (algebraMap P' P)).mapHomologicalComplex
              (ComplexShape.up ℤ)).obj complex))
          (single0 M)

end CategoryTheory.ModuleCat.NilpotentLift

end
