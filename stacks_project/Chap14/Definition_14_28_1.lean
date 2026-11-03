/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.CosimplicialObject.Homotopy.Relation
import StacksCheckRecall

@[expose] public section

/-!
@stack 019W

# Source-facing bridge for Definition 14.28.1

Definition 14.28.1 defines cosimplicial homotopy between morphisms of cosimplicial objects.
The canonical owner declarations now live in the shared library module
`AlgebraicTopology.CosimplicialObject.Homotopy`.

This file re-exports those declarations and provides source-traceability checks.
-/

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial

noncomputable section

universe v u

-- Source traceability
namespace CategoryTheory.CosimplicialObject

variable {C : Type u} [Category.{v} C]
variable {U V : CosimplicialObject C}
variable [HasFiniteProducts C]
variable (a b : U ⟶ V)

/- Definition 14.28.1 (1): a cosimplicial homotopy is represented by a morphism into the
`Δ[1]` cotensor. -/

/- Definition 14.28.1 (1): evaluation at the zero endpoint recovers `a`. -/

/- Definition 14.28.1 (1): evaluation at the one endpoint recovers `b`. -/

/- Definition 14.28.1 (2): the zigzag cosimplicial homotopy relation. -/

/- Reflexivity. -/

end CategoryTheory.CosimplicialObject
