/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat
public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Tactic.CrossRefAttribute
import ReasLib.Tactic.StacksAttribute

@[expose] public section

/-!
# Homotopy categories for tensor products and extension of scalars

The localizations and extension functors here use the same module universe
as the coefficient ring. The product of quasi-isomorphisms is the one used
by the derived tensor bifunctor.

@stack 064M
-/

open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.Functor.LeftDerived

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R S : Type u} [CommRing R] [CommRing S]
variable (σ : R →+* S)

add_to_stacks 064M "aligned module homotopy category" ModuleCat.alignedHomotopyCategory

add_to_stacks 064M "aligned module derived category" ModuleCat.alignedDerivedCategory

/-- `064M:` The canonical homotopy-to-derived localization for aligned module categories. -/
@[stacks 064M "aligned module localization"]
abbrev qh (A : Type u) [CommRing A] :
    _root_.ModuleCat.alignedHomotopyCategory A ⥤ _root_.ModuleCat.alignedDerivedCategory A :=
  DerivedCategory.Qh

/-- `064M:` Extension of scalars on aligned module homotopy categories. -/
@[stacks 064M "homotopy extension of scalars"]
abbrev homotopyExtension :
    _root_.ModuleCat.alignedHomotopyCategory R ⥤ _root_.ModuleCat.alignedHomotopyCategory S :=
  (ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)

/-- `064M:` The product of quasi-isomorphisms used by the two-variable derived tensor model. -/
@[stacks 064M "product quasi-isomorphism property for tensor"]
abbrev tensorQis (A : Type u) [CommRing A] :
    MorphismProperty
      (_root_.ModuleCat.alignedHomotopyCategory A × _root_.ModuleCat.alignedHomotopyCategory A) :=
  DerivedCategory.DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} A)

end CategoryTheory.ModuleCat.DerivedExtension.Tensor
