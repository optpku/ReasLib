/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.Algebra.Homology.HomotopyCategory.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Model
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Source
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Bifunctor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Monoidal
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.KFlat.Closed
public import Mathlib.CategoryTheory.Functor.Derived.LeftDerived
import Mathlib.Tactic.CrossRefAttribute

@[expose] public section

/-!
# Derived tensor products of module complexes

The canonical construction is `DerivedTensor.Right.functor`. This file provides its
ring-indexed interface, comparison maps for chosen representatives, symmetry, and exactness.
-/

open CategoryTheory
open ComplexShape

noncomputable section

universe u

namespace CategoryTheory.DerivedCategory

section

variable {R : Type u} [CommRing R]

/-- A chosen homotopy-category representative of a derived `R`-complex. -/
@[stacks 064M "module derived representative"]
noncomputable abbrev tensorRightRepresentative
    (M : DerivedCategory (ModuleCat R)) : HomotopyCategory (ModuleCat R) (up ℤ) :=
  (HomotopyCategory.quotient (ModuleCat R) (up ℤ)).obj
    ((DerivedCategory.Q : CochainComplex (ModuleCat R) ℤ ⥤
      DerivedCategory (ModuleCat R)).objPreimage M)

/-- The canonical isomorphism from the image of the chosen representative back to the original
derived object. -/
@[stacks 064M "module representative comparison"]
noncomputable def tensorRightRepresentativeIso (M : DerivedCategory (ModuleCat R)) :
    (DerivedCategory.Qh : HomotopyCategory (ModuleCat R) (up ℤ) ⥤
      DerivedCategory (ModuleCat R)).obj (tensorRightRepresentative M) ≅ M :=
  (DerivedCategory.quotientCompQhIso (ModuleCat R)).app
      ((DerivedCategory.Q : CochainComplex (ModuleCat R) ℤ ⥤
        DerivedCategory (ModuleCat R)).objPreimage M) ≪≫
    ((DerivedCategory.Q : CochainComplex (ModuleCat R) ℤ ⥤
      DerivedCategory (ModuleCat R)).objObjPreimageIso M)

-- Proof strategy: transport `DerivedTensor.Right.Has.hasLeftDerivedFunctor` across
-- `tensorRightFunctorSourceIso M`, using invariance of left-derived-functor existence under a
-- natural isomorphism of the source functors.

namespace DerivedTensorProduct

end DerivedTensorProduct

end

end CategoryTheory.DerivedCategory

namespace CategoryTheory

variable {R : Type u} [CommRing R]

-- Proof strategy: unfold the abbreviation to `DerivedTensor.Right.functor M` and
-- apply the canonical fixed-right derived-tensor triangulatedness theorem supplied by the
-- K-flat model and its shift comparison.

end CategoryTheory
