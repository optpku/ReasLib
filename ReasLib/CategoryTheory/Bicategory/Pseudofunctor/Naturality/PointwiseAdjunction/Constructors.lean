/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
Project repository: https://github.com/optpku/ReasLib
Mathematical reference: https://stacks.math.columbia.edu/
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.Evaluation.At.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.PointwiseAdjunction.Components

/-!
# Constructors for pointwise adjunctions

This leaf constructs pointwise adjunction data by evaluation and under identity
and composition. The representation and component accessors remain in the
narrow `PointwiseAdjunction.Components` leaf.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Pseudofunctor.StrongTrans.PointwiseAdjunction

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G : Pseudofunctor B D}
variable {η : F ⟶ G}

/-- Identity strong transformations carry their canonical pointwise identity
adjunctions. -/
@[stacks 0040 "identity pointwise adjunction"]
def id (F : Pseudofunctor B D) :
    PointwiseAdjunction (StrongTrans.id F) := fun a ↦
  ⟨𝟙 (F.obj a), Bicategory.Adjunction.id (F.obj a)⟩

/-- Pointwise adjunctions compose by composing left adjoints in the forward order and
right adjoints in the reverse order. -/
@[stacks 0040 "composition of pointwise adjunctions"]
def comp
    {H : Pseudofunctor B D} {η : F ⟶ G} {θ : G ⟶ H}
    (hη : PointwiseAdjunction η) (hθ : PointwiseAdjunction θ) :
    PointwiseAdjunction (η ≫ θ) := fun a ↦
  ⟨hθ.rightApp a ≫ hη.rightApp a, (hη.adj a).comp (hθ.adj a)⟩

/- Data audit (mathlib 4.32): `ofAdjunction`, `id`, and `comp` retain
their chosen right adjoints explicitly. Any `sorryAx` is confined to
evaluation coherence or readout equalities. -/

end Pseudofunctor.StrongTrans.PointwiseAdjunction

end CategoryTheory
