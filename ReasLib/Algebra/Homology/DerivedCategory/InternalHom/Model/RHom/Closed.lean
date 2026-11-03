/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model
public import ReasLib.Algebra.Homology.DerivedCategory.InternalHom.Model.RHom
public import ReasLib.Algebra.Homology.DerivedCategory.ModuleCat.Tensor
public import ReasLib.CategoryTheory.DerivedCategory.Monoidal.Tensor.Right.Closed
import Mathlib.Tactic.CrossRefAttribute

/-!
# Closed comparisons for canonical module RHom

This leaf contains only the optional compatibility gate between canonical module `RHom` and an
ambient closed owner.  The canonical object and its projective computations live in
`InternalHom.Model.RHom`, so users that do not need an ambient tensor comparison can import the
lighter owner directly.

This compatibility leaf uses `ModuleCat.{u} A` for `A : Type u`: Mathlib's module tensor and
closed instances currently impose that same-universe presentation.  The short canonical `RHom`
facade has the same boundary; carrier-polymorphic consumers use the separate `RHom.At` or generic
enriched owner until the corresponding closed/tensor structures are available at that universe.

@stack 0E1U
-/

@[expose] public section

noncomputable section

universe u

open CategoryTheory
open scoped _root_.DerivedInternalHom

namespace CategoryTheory.DerivedCategory.InternalHom.RHom

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]

section Selected

variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

namespace ClosedComparison

end ClosedComparison

end Selected

end CategoryTheory.DerivedCategory.InternalHom.RHom

namespace CochainComplex.ProjectiveMinus

open CategoryTheory
open CategoryTheory.DerivedCategory.InternalHom

variable {A : Type u} [CommRing A]
variable [MonoidalCategory (DerivedCategory (ModuleCat.{u} A))]
variable [BraidedCategory (DerivedCategory (ModuleCat.{u} A))]

end CochainComplex.ProjectiveMinus
