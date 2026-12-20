/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import ReasLib.LinearAlgebra.QuotientByIdeal
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.RingTheory.AdicCompletion.Algebra

/-!
# Annihilation conditions for maps of coherent formal modules

This file relates the finite stages of a morphism of coherent formal modules to explicitly
supplied maps between finite modules over affine adic completions. It also records the global,
affine-local, and finite-cover forms of kernel-and-cokernel annihilation.
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.CoherentFormalMap

/-- Explicit affine completed modules and their maps present the stages of a coherent-formal
morphism when the quotient maps commute with the supplied identifications at every positive
stage. -/
def IsAffineStagePresentation
    {X : Scheme.{u}} (I : X.IdealSheafData)
    {F G : CoherentFormalModules X I} (alpha : F ⟶ G)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj)
    (sourceEquiv : (U : X.affineOpens) → (n : ℕ+) →
      let sections : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
      ((M U).obj ⧸
          I.ideal U ^ (n : ℕ) • (⊤ : Submodule Γ(X, U.1) (M U).obj)) ≃ₗ[Γ(X, U.1)]
        sections)
    (targetEquiv : (U : X.affineOpens) → (n : ℕ+) →
      let sections : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
      ((N U).obj ⧸
          I.ideal U ^ (n : ℕ) • (⊤ : Submodule Γ(X, U.1) (N U).obj)) ≃ₗ[Γ(X, U.1)]
        sections) : Prop :=
  ∀ (U : X.affineOpens) (n : ℕ+),
    let source : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
    let target : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
    let stageMap : source ⟶ target := (alpha.hom.app (op (n : ℕ))).hom.val.app (op U.1)
    let sourceIso : _ ≃ₗ[Γ(X, U.1)] source := sourceEquiv U n
    let targetIso : _ ≃ₗ[Γ(X, U.1)] target := targetEquiv U n
    targetIso.toLinearMap ∘ₗ
        (((completedMap U).restrictScalars Γ(X, U.1)).quotientMapByIdealPower
          (I.ideal U) n) =
      stageMap.hom ∘ₗ sourceIso.toLinearMap

/-- Unfold the commuting condition defining an affine presentation of all positive stages. -/
theorem isAffineStagePresentation_iff
    {X : Scheme.{u}} (I : X.IdealSheafData)
    {F G : CoherentFormalModules X I} (alpha : F ⟶ G)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj)
    (sourceEquiv : (U : X.affineOpens) → (n : ℕ+) →
      let sections : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
      ((M U).obj ⧸
          I.ideal U ^ (n : ℕ) • (⊤ : Submodule Γ(X, U.1) (M U).obj)) ≃ₗ[Γ(X, U.1)]
        sections)
    (targetEquiv : (U : X.affineOpens) → (n : ℕ+) →
      let sections : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
      ((N U).obj ⧸
          I.ideal U ^ (n : ℕ) • (⊤ : Submodule Γ(X, U.1) (N U).obj)) ≃ₗ[Γ(X, U.1)]
        sections) :
    IsAffineStagePresentation I alpha M N completedMap sourceEquiv targetEquiv ↔
      ∀ (U : X.affineOpens) (n : ℕ+),
        let source : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
        let target : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
        let stageMap : source ⟶ target := (alpha.hom.app (op (n : ℕ))).hom.val.app (op U.1)
        let sourceIso : _ ≃ₗ[Γ(X, U.1)] source := sourceEquiv U n
        let targetIso : _ ≃ₗ[Γ(X, U.1)] target := targetEquiv U n
        targetIso.toLinearMap ∘ₗ
            (((completedMap U).restrictScalars Γ(X, U.1)).quotientMapByIdealPower
              (I.ideal U) n) =
          stageMap.hom ∘ₗ sourceIso.toLinearMap :=
  Iff.rfl

/-- One positive power of an ideal sheaf annihilates the kernels and cokernels of every positive
stage of a coherent-formal morphism on every affine open. -/
def StagesHaveUniformKernelCokernelAnnihilation
    {X : Scheme.{u}} {I : X.IdealSheafData} (K : X.IdealSheafData)
    {F G : CoherentFormalModules X I} (alpha : F ⟶ G) : Prop :=
  ∃ t : ℕ, 1 ≤ t ∧ ∀ (U : X.affineOpens) (n : ℕ+),
    let source : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
    let target : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
    let stageMap : source ⟶ target := (alpha.hom.app (op (n : ℕ))).hom.val.app (op U.1)
    ∀ a ∈ K.ideal U ^ t,
      (∀ x : source, stageMap.hom x = 0 → a • x = 0) ∧
        ∀ y : target, a • y ∈ stageMap.hom.range

/-- Unfold uniform kernel-and-cokernel annihilation across all positive stages and affine opens. -/
theorem stagesHaveUniformKernelCokernelAnnihilation_iff
    {X : Scheme.{u}} {I : X.IdealSheafData} (K : X.IdealSheafData)
    {F G : CoherentFormalModules X I} (alpha : F ⟶ G) :
    StagesHaveUniformKernelCokernelAnnihilation K alpha ↔
      ∃ t : ℕ, 1 ≤ t ∧ ∀ (U : X.affineOpens) (n : ℕ+),
        let source : ModuleCat Γ(X, U.1) := ((F.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
        let target : ModuleCat Γ(X, U.1) := ((G.obj).obj (op (n : ℕ))).obj.val.obj (op U.1)
        let stageMap : source ⟶ target := (alpha.hom.app (op (n : ℕ))).hom.val.app (op U.1)
        ∀ a ∈ K.ideal U ^ t,
          (∀ x : source, stageMap.hom x = 0 → a • x = 0) ∧
            ∀ y : target, a • y ∈ stageMap.hom.range :=
  Iff.rfl

/-- On every affine open, an explicitly supplied completed map has kernel and cokernel
annihilated by some positive power of the corresponding ideal. -/
def AffineMapsHaveKernelCokernelAnnihilation
    {X : Scheme.{u}} (I K : X.IdealSheafData)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj) : Prop :=
  ∀ U : X.affineOpens,
    LinearMap.HasKernelCokernelAnnihilatedByPower (K.ideal U)
      ((completedMap U).restrictScalars Γ(X, U.1))

/-- Unfold affine-local kernel-and-cokernel annihilation for the completed maps. -/
theorem affineMapsHaveKernelCokernelAnnihilation_iff
    {X : Scheme.{u}} (I K : X.IdealSheafData)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj) :
    AffineMapsHaveKernelCokernelAnnihilation I K M N completedMap ↔
      ∀ U : X.affineOpens,
        LinearMap.HasKernelCokernelAnnihilatedByPower (K.ideal U)
          ((completedMap U).restrictScalars Γ(X, U.1)) :=
  Iff.rfl

/-- A finite affine open cover has completed maps whose kernels and cokernels are each
annihilated by a positive power of the corresponding ideal. -/
def AffineMapsHaveKernelCokernelAnnihilationOnFiniteCover
    {X : Scheme.{u}} (I K : X.IdealSheafData)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj) : Prop :=
  ∃ s : Finset X.affineOpens,
    (∀ x : X, ∃ U ∈ s, x ∈ (U : Set X)) ∧
      ∀ U ∈ s, LinearMap.HasKernelCokernelAnnihilatedByPower (K.ideal U)
        ((completedMap U).restrictScalars Γ(X, U.1))

/-- Unfold kernel-and-cokernel annihilation on a finite affine open cover. -/
theorem affineMapsHaveKernelCokernelAnnihilationOnFiniteCover_iff
    {X : Scheme.{u}} (I K : X.IdealSheafData)
    (M N : (U : X.affineOpens) →
      FGModuleCat (AdicCompletion (I.ideal U) Γ(X, U.1)))
    [(U : X.affineOpens) → Module Γ(X, U.1) (M U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (M U).obj]
    [(U : X.affineOpens) → Module Γ(X, U.1) (N U).obj]
    [(U : X.affineOpens) →
      IsScalarTower Γ(X, U.1) (AdicCompletion (I.ideal U) Γ(X, U.1)) (N U).obj]
    (completedMap : (U : X.affineOpens) →
      (M U).obj →ₗ[AdicCompletion (I.ideal U) Γ(X, U.1)] (N U).obj) :
    AffineMapsHaveKernelCokernelAnnihilationOnFiniteCover I K M N completedMap ↔
      ∃ s : Finset X.affineOpens,
        (∀ x : X, ∃ U ∈ s, x ∈ (U : Set X)) ∧
          ∀ U ∈ s, LinearMap.HasKernelCokernelAnnihilatedByPower (K.ideal U)
            ((completedMap U).restrictScalars Γ(X, U.1)) :=
  Iff.rfl

end AlgebraicGeometry.Scheme.CoherentFormalMap
