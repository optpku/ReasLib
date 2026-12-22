/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Coherent
public import Mathlib.CategoryTheory.ObjectProperty.EpiMono
public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import ReasLib.CategoryTheory.ObjectProperty.Representatives
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Free.Basic
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.Monoidal.Ringed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.SheafificationAdjunction
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.TensorUnit
public import ReasLib.CategoryTheory.Monoidal.Invertible
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.FiniteFreeRetract
public import ReasLib.CategoryTheory.Monoidal.Flat
public import ReasLib.CategoryTheory.Monoidal.Invertible.Closed
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.InternalHom
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Affine
import ReasLib.AlgebraicGeometry.Scheme.Module.FiniteLocallyFree.Rank
public import ReasLib.Algebra.Category.ModuleCat.Sheaf.RingedSite.Ideal
public import ReasLib.CategoryTheory.MonoidalCategory.TensorPower
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.GlobalSections.Linear
public import ReasLib.AlgebraicGeometry.Scheme.IdealSheafData.Spec
public import ReasLib.AlgebraicGeometry.Scheme.IdealSubobject
public import ReasLib.AlgebraicGeometry.Scheme.Module.Sections
public import ReasLib.AlgebraicGeometry.Scheme.Module.Support
import ReasLib.AlgebraicGeometry.Scheme.Module.Support.IdealPower
import ReasLib.CategoryTheory.ObjectProperty.WeakSerre
import ReasLib.AlgebraicGeometry.Scheme.ClosedSubscheme.Reduced

/-!
# Dévissage of coherent module sheaves

This module records constructions of coherent module sheaves from ideal sheaves on integral
closed subschemes.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped ModuleRestriction ZeroObject

noncomputable section

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- A property of module sheaves is preserved by short exact extensions of coherent modules. -/
def DevissageShortExactClosed {X : Scheme.{u}} (P : X.Modules → Prop) : Prop :=
  ∀ {S : ShortComplex X.Modules}, S.ShortExact →
    S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
    P S.X₁ → P S.X₃ → P S.X₂

/-- Short-exact closure is equivalent to preservation by every coherent short exact
extension. -/
theorem devissageShortExactClosed_iff {X : Scheme.{u}} (P : X.Modules → Prop) :
    DevissageShortExactClosed P ↔
      ∀ {S : ShortComplex X.Modules}, S.ShortExact →
        S.X₁.IsCoherent → S.X₂.IsCoherent → S.X₃.IsCoherent →
        P S.X₁ → P S.X₃ → P S.X₂ := Iff.rfl

/-- A property of coherent module sheaves descends from every nonempty finite self-coproduct. -/
def DevissageDescendsFromFiniteCoproducts {X : Scheme.{u}} (P : X.Modules → Prop) : Prop :=
  ∀ (ℱ : X.Modules), ℱ.IsCoherent → ∀ (r : ℕ), 0 < r →
    P (∐ fun _ : Fin r ↦ ℱ) → P ℱ

/-- Descent from finite self-coproducts is equivalent to descent for every coherent module and
every positive number of summands. -/
theorem devissageDescendsFromFiniteCoproducts_iff
    {X : Scheme.{u}} (P : X.Modules → Prop) :
    DevissageDescendsFromFiniteCoproducts P ↔
      ∀ (ℱ : X.Modules), ℱ.IsCoherent → ∀ (r : ℕ), 0 < r →
        P (∐ fun _ : Fin r ↦ ℱ) → P ℱ := Iff.rfl

/-- A property holds for pushforwards of quasicoherent ideal sheaves from every integral closed
subscheme whose support is properly contained in a fixed irreducible closed subset. -/
def DevissageHoldsOnProperIntegralIdealPushforwards
    {X : Scheme.{u}} (Z₀ : TopologicalSpace.IrreducibleCloseds X)
    (P : X.Modules → Prop) : Prop :=
  ∀ (Z : X.IdealSheafData), IsIntegral Z.subscheme →
    (Z.support : Set X) ⊂ (Z₀ : Set X) →
      ∀ I : Subobject (SheafOfModules.unit Z.subscheme.ringCatSheaf : Z.subscheme.Modules),
        (Subobject.underlying.obj I : Z.subscheme.Modules).IsQuasicoherent →
          P ((Scheme.Modules.pushforward Z.subschemeι).obj
            (Subobject.underlying.obj I : Z.subscheme.Modules))

/-- The ideal-pushforward condition is equivalent to its value on every quasicoherent ideal
sheaf over every integral closed subscheme with properly smaller support. -/
theorem devissageHoldsOnProperIntegralIdealPushforwards_iff
    {X : Scheme.{u}} (Z₀ : TopologicalSpace.IrreducibleCloseds X)
    (P : X.Modules → Prop) :
    DevissageHoldsOnProperIntegralIdealPushforwards Z₀ P ↔
      ∀ (Z : X.IdealSheafData), IsIntegral Z.subscheme →
        (Z.support : Set X) ⊂ (Z₀ : Set X) →
          ∀ I : Subobject
              (SheafOfModules.unit Z.subscheme.ringCatSheaf : Z.subscheme.Modules),
            (Subobject.underlying.obj I : Z.subscheme.Modules).IsQuasicoherent →
              P ((Scheme.Modules.pushforward Z.subschemeι).obj
                (Subobject.underlying.obj I : Z.subscheme.Modules)) := Iff.rfl

/-- A property of coherent module sheaves satisfies two-out-of-three for short exact sequences. -/
structure DevissageTwoOutOfThree
    {X : Scheme.{u}} (P : X.Modules → Prop) : Prop where
  /-- If the left and middle terms satisfy the property, then so does the right term. -/
  right_of_left_middle {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hP₁ : P S.X₁) (hP₂ : P S.X₂) : P S.X₃
  /-- If the left and right terms satisfy the property, then so does the middle term. -/
  middle_of_left_right {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hP₁ : P S.X₁) (hP₃ : P S.X₃) : P S.X₂
  /-- If the middle and right terms satisfy the property, then so does the left term. -/
  left_of_middle_right {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hP₂ : P S.X₂) (hP₃ : P S.X₃) : P S.X₁

/-- A module property satisfies two-out-of-three for coherent short exact sequences whose terms
are supported on a fixed closed subscheme. -/
structure DevissageTwoOutOfThreeOnSupport
    {X : Scheme.{u}} (Z₀ : X.IdealSheafData) (P : X.Modules → Prop) : Prop where
  /-- If the left and middle terms satisfy the property, then so does the right term. -/
  right_of_left_middle {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hSupp₁ : moduleSupport S.X₁ ⊆ (Z₀.support : Set X))
    (hSupp₂ : moduleSupport S.X₂ ⊆ (Z₀.support : Set X))
    (hSupp₃ : moduleSupport S.X₃ ⊆ (Z₀.support : Set X))
    (hP₁ : P S.X₁) (hP₂ : P S.X₂) : P S.X₃
  /-- If the left and right terms satisfy the property, then so does the middle term. -/
  middle_of_left_right {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hSupp₁ : moduleSupport S.X₁ ⊆ (Z₀.support : Set X))
    (hSupp₂ : moduleSupport S.X₂ ⊆ (Z₀.support : Set X))
    (hSupp₃ : moduleSupport S.X₃ ⊆ (Z₀.support : Set X))
    (hP₁ : P S.X₁) (hP₃ : P S.X₃) : P S.X₂
  /-- If the middle and right terms satisfy the property, then so does the left term. -/
  left_of_middle_right {S : ShortComplex X.Modules}
    (hS : S.ShortExact)
    (h₁ : S.X₁.IsCoherent) (h₂ : S.X₂.IsCoherent) (h₃ : S.X₃.IsCoherent)
    (hSupp₁ : moduleSupport S.X₁ ⊆ (Z₀.support : Set X))
    (hSupp₂ : moduleSupport S.X₂ ⊆ (Z₀.support : Set X))
    (hSupp₃ : moduleSupport S.X₃ ⊆ (Z₀.support : Set X))
    (hP₂ : P S.X₂) (hP₃ : P S.X₃) : P S.X₁

/-- Restrict a global two-out-of-three law to modules supported on a closed subscheme. -/
def DevissageTwoOutOfThree.onSupport
    {X : Scheme.{u}} {P : X.Modules → Prop} (hP : DevissageTwoOutOfThree P)
    (Z₀ : X.IdealSheafData) :
    DevissageTwoOutOfThreeOnSupport Z₀ P where
  right_of_left_middle hS h₁ h₂ h₃ _ _ _ hP₁ hP₂ :=
    hP.right_of_left_middle hS h₁ h₂ h₃ hP₁ hP₂
  middle_of_left_right hS h₁ h₂ h₃ _ _ _ hP₁ hP₃ :=
    hP.middle_of_left_right hS h₁ h₂ h₃ hP₁ hP₃
  left_of_middle_right hS h₁ h₂ h₃ _ _ _ hP₂ hP₃ :=
    hP.left_of_middle_right hS h₁ h₂ h₃ hP₂ hP₃

/-- Restrict a support-relative two-out-of-three law along an inclusion of closed supports. -/
def DevissageTwoOutOfThreeOnSupport.restrict
    {X : Scheme.{u}} {Z₀ Z₁ : X.IdealSheafData} {P : X.Modules → Prop}
    (hP : DevissageTwoOutOfThreeOnSupport Z₀ P)
    (hZ : (Z₁.support : Set X) ⊆ (Z₀.support : Set X)) :
    DevissageTwoOutOfThreeOnSupport Z₁ P where
  right_of_left_middle hS h₁ h₂ h₃ hSupp₁ hSupp₂ hSupp₃ hP₁ hP₂ :=
    hP.right_of_left_middle hS h₁ h₂ h₃ (hSupp₁.trans hZ) (hSupp₂.trans hZ)
      (hSupp₃.trans hZ) hP₁ hP₂
  middle_of_left_right hS h₁ h₂ h₃ hSupp₁ hSupp₂ hSupp₃ hP₁ hP₃ :=
    hP.middle_of_left_right hS h₁ h₂ h₃ (hSupp₁.trans hZ) (hSupp₂.trans hZ)
      (hSupp₃.trans hZ) hP₁ hP₃
  left_of_middle_right hS h₁ h₂ h₃ hSupp₁ hSupp₂ hSupp₃ hP₂ hP₃ :=
    hP.left_of_middle_right hS h₁ h₂ h₃ (hSupp₁.trans hZ) (hSupp₂.trans hZ)
      (hSupp₃.trans hZ) hP₂ hP₃

end AlgebraicGeometry.Scheme.Modules
