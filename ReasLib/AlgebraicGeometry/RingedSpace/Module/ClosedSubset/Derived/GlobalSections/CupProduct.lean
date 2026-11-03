/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicGeometry.RingedSpace.Module.ClosedSubset.Derived.GlobalSections
public import ReasLib.AlgebraicGeometry.RingedSpace.Module.Derived.Tensor.Bifunctor
public import ReasLib.CategoryTheory.Monoidal.CohomologyProduct
import Mathlib.CategoryTheory.CommSq
import Mathlib.Tactic.CrossRefAttribute

/-!
# Supported cup products on derived global sections

This leaf owns the source-independent interface used by the closed-support cup product.  The
supported morphism and its ambient realization are concrete fields; only compatibility equations
are propositions.  A geometric construction can fill the fields using the relative adjunction and
`Adjunction.supportTensorOfFunctors` (or a specialized mate producer), while downstream results need
only this model and its specification.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.DerivedCategory
open AlgebraicGeometry
open AlgebraicGeometry.RingedSpace
open ModuleDerived.Tensor
open scoped RingedSpaceTensor

open scoped RingedSpaceClosedSupport

noncomputable section

universe u

namespace AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport

variable {X : RingedSpace.{u}}

end AlgebraicGeometry.RingedSpace.ClosedSubset.GlobalSectionsWithSupport
