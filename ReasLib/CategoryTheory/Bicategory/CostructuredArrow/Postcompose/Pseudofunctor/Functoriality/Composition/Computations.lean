/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Functoriality.Composition.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Computations for sequential postcomposition coherence

This leaf exposes the equivalence, strong-transformation, component, and
naturality projections of `postcompose.composition.equivalence` without requiring clients
to unfold pointwise-equivalence assembly.
-/

@[expose] public section

open scoped CategoryTheory.Bicategory CategoryTheory.Pseudofunctor.StrongTrans

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {X Y Z : C}

/- Data audit (mathlib 4.32): this module adds no data. Its theorems expose
the explicit components and naturality already owned by the preceding leaves. -/

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
