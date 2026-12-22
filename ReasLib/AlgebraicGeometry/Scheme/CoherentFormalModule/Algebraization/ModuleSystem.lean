/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.Scheme.AffineAlgebraization
public import ReasLib.AlgebraicGeometry.Scheme.CoherentFormalModule.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Module.IdealPower.Predicate
public import ReasLib.CategoryTheory.InverseSystem.Sequential.FGModuleCat

/-!
# Finite module systems for affine algebraization

An `AffineAlgebraizationSetup.ModuleSystem` is an inverse system of finite
modules in which stage `Mₙ` is annihilated by `I ^ n`. The successor map then
factors through `Mₙ₊₁ / I^n Mₙ₊₁`. The system requires the kernel and cokernel
of this induced map to be torsion for powers of the auxiliary ideal `S.a`.

The module also defines the associated sheaf on `Spec A` of a finite
`A`-module and the sheaf morphism associated to a linear map.
-/

@[expose] public section

open CategoryTheory Opposite
open CategoryTheory.Limits

noncomputable section

universe u

namespace AlgebraicGeometry.AffineAlgebraizationSetup

variable {A : Type u} [CommRing A] [IsNoetherianRing A]

namespace ModuleSystem

/-- The ideal-power submodule at stage `n + 1` lies in the kernel of the successor map
when stage `n` is annihilated by `I ^ n`. -/
theorem powerSubmodule_le_stepKernel (I : Ideal A)
    (F : SequentialInverseSystem (FGModuleCat A))
    (annihilated : ∀ n : ℕ,
      I ^ n • (⊤ : Submodule A (F.stageModule n)) = ⊥) (n : ℕ) :
    I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))) ≤
      (F.stepLinearMap n).ker := by
  refine Submodule.smul_le.mpr ?_
  intro a ha x _
  change F.stepLinearMap n (a • x) = 0
  rw [map_smul]
  have h : a • F.stepLinearMap n x ∈
      I ^ n • (⊤ : Submodule A (F.stageModule n)) :=
    Submodule.smul_mem_smul ha Submodule.mem_top
  simpa only [annihilated n, Submodule.mem_bot] using h

/-- The successor map induced on the quotient of stage `n + 1` by `I ^ n`. -/
def inducedQuotientStep (S : AffineAlgebraizationSetup A)
    (F : SequentialInverseSystem (FGModuleCat A))
    (annihilated : ∀ n : ℕ,
      S.I ^ n • (⊤ : Submodule A (F.stageModule n)) = ⊥) (n : ℕ) :
    (F.stageModule (n + 1) ⧸
      (S.I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))))) →ₗ[A]
        F.stageModule n :=
  Submodule.liftQ
    (S.I ^ n • (⊤ : Submodule A (F.stageModule (n + 1))))
    (F.stepLinearMap n) (powerSubmodule_le_stepKernel S.I F annihilated n)

end ModuleSystem

/-- A finite-module inverse system satisfying the annihilation and power-torsion
conditions of the affine algebraization setup. -/
structure ModuleSystem (S : AffineAlgebraizationSetup A) where
  /-- The inverse system of finite `A`-modules. -/
  system : SequentialInverseSystem (FGModuleCat A)
  /-- Stage `n` is annihilated by `I ^ n`. -/
  annihilated : ∀ n : ℕ,
    S.I ^ n • (⊤ : Submodule A (system.stageModule n)) = ⊥
  /-- The kernel of the induced quotient transition is `a`-power torsion. -/
  transitionKernelTorsion : ∀ n : ℕ,
    Module.IsIdealPowerTorsion S.a
      (ModuleSystem.inducedQuotientStep S system annihilated n).ker
  /-- The cokernel of the induced quotient transition is `a`-power torsion. -/
  transitionCokernelTorsion : ∀ n : ℕ,
    Module.IsIdealPowerTorsion S.a
      (system.stageModule n ⧸
        (ModuleSystem.inducedQuotientStep S system annihilated n).range)

namespace ModuleSystem

/-- Construct a module system from an inverse system satisfying the three source conditions. -/
def of (S : AffineAlgebraizationSetup A)
    (system : SequentialInverseSystem (FGModuleCat A))
    (annihilated : ∀ n : ℕ,
      S.I ^ n • (⊤ : Submodule A (system.stageModule n)) = ⊥)
    (transitionKernelTorsion : ∀ n : ℕ,
      Module.IsIdealPowerTorsion S.a
        (inducedQuotientStep S system annihilated n).ker)
    (transitionCokernelTorsion : ∀ n : ℕ,
      Module.IsIdealPowerTorsion S.a
        (system.stageModule n ⧸ (inducedQuotientStep S system annihilated n).range)) :
    ModuleSystem S where
  system := system
  annihilated := annihilated
  transitionKernelTorsion := transitionKernelTorsion
  transitionCokernelTorsion := transitionCokernelTorsion

/-- The quotient transition attached to a module system. -/
def quotientStep (S : AffineAlgebraizationSetup A) (M : ModuleSystem S) (n : ℕ) :
    (M.system.stageModule (n + 1) ⧸
      (S.I ^ n • (⊤ : Submodule A (M.system.stageModule (n + 1))))) →ₗ[A]
        M.system.stageModule n :=
  inducedQuotientStep S M.system M.annihilated n

/-- The class of an element in the source of the induced quotient transition. -/
def quotientClass (S : AffineAlgebraizationSetup A) (M : ModuleSystem S)
    (n : ℕ) (x : M.system.stageModule (n + 1)) :
    M.system.stageModule (n + 1) ⧸
      (S.I ^ n • (⊤ : Submodule A (M.system.stageModule (n + 1)))) :=
  Submodule.mkQ
    (S.I ^ n • (⊤ : Submodule A (M.system.stageModule (n + 1)))) x

/-- The induced quotient transition sends the class of `x` to the successor transition of `x`. -/
theorem quotientStep_mk (S : AffineAlgebraizationSetup A) (M : ModuleSystem S)
    (n : ℕ) (x : M.system.stageModule (n + 1)) :
    M.quotientStep S n (M.quotientClass S n x) =
      M.system.stepLinearMap n x := rfl

/-- The defining conditions of a module system, exposed together in source order. -/
theorem spec (S : AffineAlgebraizationSetup A) (M : ModuleSystem S) :
    (∀ n : ℕ, S.I ^ n • (⊤ : Submodule A (M.system.stageModule n)) = ⊥) ∧
    (∀ n : ℕ, Module.IsIdealPowerTorsion S.a (M.quotientStep S n).ker) ∧
    ∀ n : ℕ, Module.IsIdealPowerTorsion S.a
      (M.system.stageModule n ⧸ (M.quotientStep S n).range) :=
  ⟨M.annihilated, M.transitionKernelTorsion, M.transitionCokernelTorsion⟩

end ModuleSystem

/-- The associated module sheaf on `Spec A` of a finite `A`-module. -/
def tildeObject (M : FGModuleCat A) :=
  (tilde.functor (CommRingCat.of A)).obj M.obj

/-- The associated morphism of module sheaves on `Spec A`. -/
def tildeMap {M N : FGModuleCat A} (f : M ⟶ N) :
    tildeObject M ⟶ tildeObject N :=
  (tilde.functor (CommRingCat.of A)).map f.hom

namespace ModuleSystem

end ModuleSystem

end AlgebraicGeometry.AffineAlgebraizationSetup
