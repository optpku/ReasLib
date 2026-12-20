/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.ScalarExtension
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal.Cochain
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Functor.Derived.TensorComparison
public import ReasLib.CategoryTheory.Monoidal.Functor.TensorComparison
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Tensor preservation for derived scalar extension

@stack 064M

This leaf owns the derived tensor comparison attached to extension of scalars.  The homotopy-level
tensorator and the two left-derived model conditions are named separately, so downstream proofs can
reuse exactly the certificate they have.  The optional bridge to the ambient derived-category
tensor is explicit: no monoidal structure or model identification is manufactured here.

The convenience aliases in this file use the aligned module universe `ModuleCat.{u, u}`.  The
carrier-polymorphic scalar-extension and `RHom.At` APIs remain the owners for independent ring and
carrier universes.  The model-family bridge also expects its `Model` values to be built over the
ambient `MonoidalCategory` instances in scope; downstream code should preserve those instances
rather than rebinding them locally.
-/

open CategoryTheory CategoryTheory.DerivedCategory CategoryTheory.Limits
  CategoryTheory.MonoidalCategory ComplexShape
open CategoryTheory.Functor.LeftDerived

noncomputable section

universe u

namespace CategoryTheory.ModuleCat.DerivedExtension.Tensor

variable {R S : Type u} [CommRing R] [CommRing S]
variable (σ : R →+* S)

/-- `064M:` The homotopy category of modules over a commutative ring in the aligned universe. -/
@[stacks 064M "aligned module homotopy category"]
abbrev homotopy (A : Type u) [CommRing A] :=
  HomotopyCategory (ModuleCat.{u} A) (up ℤ)

/-- `064M:` The derived category of modules over a commutative ring in the aligned universe. -/
@[stacks 064M "aligned module derived category"]
abbrev derived (A : Type u) [CommRing A] :=
  DerivedCategory (ModuleCat.{u} A)

/-- `064M:` The canonical homotopy-to-derived localization for aligned module categories. -/
@[stacks 064M "aligned module localization"]
abbrev qh (A : Type u) [CommRing A] : homotopy A ⥤ derived A :=
  DerivedCategory.Qh

/-- `064M:` Extension of scalars on aligned module homotopy categories. -/
@[stacks 064M "homotopy extension of scalars"]
abbrev homotopyExtension : homotopy R ⥤ homotopy S :=
  (ModuleCat.extendScalars σ).mapHomotopyCategory (up ℤ)

/-- `064M:` The product of quasi-isomorphisms used by the two-variable derived tensor model. -/
@[stacks 064M "product quasi-isomorphism property for tensor"]
abbrev tensorQis (A : Type u) [CommRing A] :
    MorphismProperty (homotopy A × homotopy A) :=
  DerivedCategory.DerivedTensor.Bifunctor.qis (C := ModuleCat.{u} A)

end CategoryTheory.ModuleCat.DerivedExtension.Tensor
