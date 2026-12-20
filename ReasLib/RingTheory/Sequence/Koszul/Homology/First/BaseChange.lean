/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.TensorProduct.Pi
public import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.Algebra.Category.ModuleCat.ChangeOfRings.Restrict
public import ReasLib.Algebra.Homology.ShortComplex.ChangeOfRings
public import ReasLib.RingTheory.Sequence.Koszul.Homology.First

/-!
# Base change for first Koszul homology

The public comparison is a morphism in `ModuleCat A'`.  Restriction and extension of scalars are
kept as explicit functors, avoiding ambient module-instance diamonds.  Its construction is the
homology map of the coordinatewise comparison between the low-degree Koszul chain models.

@stack 063Q
-/

@[expose] public section

noncomputable section

universe u v

open CategoryTheory CategoryTheory.Limits
open Algebra.TensorProduct
open scoped TensorProduct

namespace KoszulComplex.Homology.H1.BaseChange

variable {A B A' : Type u} [CommRing A] [CommRing B] [CommRing A']
variable [Algebra A B] [Algebra A A'] {n : ℕ}

/-- The image of a finite family in the tensor-product ring `A' ⊗[A] B`. -/
@[stacks 063Q "base-changed Koszul family"]
abbrev family (f : Fin n → B) : Fin n → A' ⊗[A] B :=
  fun i ↦ includeRight (f i)

/-- A power of the regular `B`-module, restricted to `A`. -/
@[stacks 063Q "restricted source power for Koszul base change"]
abbrev sourcePower (ι : Type v) : ModuleCat.{max u v} A :=
  (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B (ι → B))

/-- A power of the tensor-product ring, restricted directly along
`A → A' ⊗[A] B`. -/
@[stacks 063Q "directly restricted target power for Koszul base change"]
abbrev directTargetPower (ι : Type v) : ModuleCat.{max u v} A :=
  (ModuleCat.restrictScalars (algebraMap A (A' ⊗[A] B))).obj
    (ModuleCat.of (A' ⊗[A] B) (ι → A' ⊗[A] B))

/-- A power of the tensor-product ring, restricted along `A → A' → A' ⊗[A] B`. -/
@[stacks 063Q "successively restricted target power for Koszul base change"]
abbrev targetPower (ι : Type v) : ModuleCat.{max u v} A :=
  (ModuleCat.restrictScalars (algebraMap A A')).obj
    ((ModuleCat.restrictScalars (algebraMap A' (A' ⊗[A] B))).obj
      (ModuleCat.of (A' ⊗[A] B) (ι → A' ⊗[A] B)))

/-- Direct and successive restriction of a tensor-product power are canonically isomorphic. -/
@[stacks 063Q "comparison of direct and successive restriction on powers"]
def targetPowerIso (ι : Type v) :
    directTargetPower (A := A) (B := B) (A' := A') ι ≅
      targetPower (A := A) (B := B) (A' := A') ι :=
  ModuleCat.restrictScalarsComp'App
    (algebraMap A A') (algebraMap A' (A' ⊗[A] B))
    (algebraMap A (A' ⊗[A] B))
    (IsScalarTower.algebraMap_eq A A' (A' ⊗[A] B))
    (ModuleCat.of (A' ⊗[A] B) (ι → A' ⊗[A] B))

/-- Coordinatewise application of the canonical map `B → A' ⊗[A] B` on the canonical
`A`-module structures. -/
@[stacks 063Q "coordinatewise tensor-product base-change map"]
def canonicalPiLinearMap (ι : Type v) :
    (ι → B) →ₗ[A] (ι → A' ⊗[A] B) :=
  LinearMap.pi fun i ↦
    (includeRight (R := A) (A := A') (B := B)).toLinearMap.comp
      (LinearMap.proj (R := A) (φ := fun _ : ι ↦ B) i)

/-- Coordinatewise application of `B → A' ⊗[A] B`, viewed between the explicit restricted-scalar
module objects. -/
@[stacks 063Q "coordinatewise map between restricted powers"]
def piMap (ι : Type v) :
    sourcePower (A := A) (B := B) ι ⟶ targetPower (A := A) (B := B) (A' := A') ι :=
  (ModuleCat.RestrictScalars.identityIso (R := A) (S := B) (ι → B)).hom ≫
    ModuleCat.ofHom (canonicalPiLinearMap (A := A) (B := B) (A' := A') ι) ≫
      (ModuleCat.RestrictScalars.identityIso
        (R := A) (S := A' ⊗[A] B) (ι → A' ⊗[A] B)).inv ≫
        (targetPowerIso (A := A) (B := B) (A' := A') ι).hom

/-- The regular `B`-module restricted to `A`. -/
@[stacks 063Q "restricted source regular module"]
abbrev sourceRing : ModuleCat A :=
  (ModuleCat.restrictScalars (algebraMap A B)).obj (ModuleCat.of B B)

/-- The tensor-product ring restricted directly along `A → A' ⊗[A] B`. -/
@[stacks 063Q "directly restricted target regular module"]
abbrev directTargetRing : ModuleCat A :=
  (ModuleCat.restrictScalars (algebraMap A (A' ⊗[A] B))).obj
    (ModuleCat.of (A' ⊗[A] B) (A' ⊗[A] B))

/-- The tensor-product ring restricted along `A → A' → A' ⊗[A] B`. -/
@[stacks 063Q "successively restricted target regular module"]
abbrev targetRing : ModuleCat A :=
  (ModuleCat.restrictScalars (algebraMap A A')).obj
    ((ModuleCat.restrictScalars (algebraMap A' (A' ⊗[A] B))).obj
      (ModuleCat.of (A' ⊗[A] B) (A' ⊗[A] B)))

/-- Direct and successive restriction of the tensor-product ring are canonically isomorphic. -/
@[stacks 063Q "comparison of direct and successive restriction on regular modules"]
def targetRingIso :
    directTargetRing (A := A) (B := B) (A' := A') ≅
      targetRing (A := A) (B := B) (A' := A') :=
  ModuleCat.restrictScalarsComp'App
    (algebraMap A A') (algebraMap A' (A' ⊗[A] B))
    (algebraMap A (A' ⊗[A] B))
    (IsScalarTower.algebraMap_eq A A' (A' ⊗[A] B))
    (ModuleCat.of (A' ⊗[A] B) (A' ⊗[A] B))

/-- The canonical map `B → A' ⊗[A] B` on the canonical `A`-module structures. -/
@[stacks 063Q "canonical tensor-product ring map as a linear map"]
def canonicalRingLinearMap : B →ₗ[A] A' ⊗[A] B :=
  (includeRight (R := A) (A := A') (B := B)).toLinearMap

/-- The canonical map `B → A' ⊗[A] B`, viewed between the scalar-restricted regular modules. -/
@[stacks 063Q "canonical map between restricted regular modules"]
def ringMap : sourceRing (A := A) (B := B) ⟶ targetRing (A := A) (B := B) (A' := A') :=
  (ModuleCat.RestrictScalars.identityIso (R := A) (S := B) B).hom ≫
    ModuleCat.ofHom (canonicalRingLinearMap (A := A) (B := B) (A' := A')) ≫
      (ModuleCat.RestrictScalars.identityIso
        (R := A) (S := A' ⊗[A] B) (A' ⊗[A] B)).inv ≫
        (targetRingIso (A := A) (B := B) (A' := A')).hom

end KoszulComplex.Homology.H1.BaseChange
