/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

import Mathlib.Tactic.CrossRefAttribute
public import ReasLib.CategoryTheory.Bicategory.Equivalence.StrictPseudofunctor
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans

/-!
# Pointwise equivalences of pseudofunctors

Objectwise evaluation of bicategorical equivalences in a pseudofunctor bicategory.
-/

@[expose] public section

universe wB vB uB wD vD uD

namespace CategoryTheory

open scoped Bicategory Pseudofunctor.StrongTrans

namespace Bicategory.Equivalence

variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {D : Type uD} [Bicategory.{wD, vD} D]
variable {F G H : Pseudofunctor B D}

/- Proof strategy: unfold `app`; combine `StrictPseudofunctor.mapEquivalence.hom` with
`Pseudofunctor.evaluationAt.map`. -/

/- Proof strategy: unfold `app`; combine `StrictPseudofunctor.mapEquivalence.inv` with
`Pseudofunctor.evaluationAt.map`. -/

/- Proof strategy: unfold `app` and the mapped unit. The identity and composition comparisons
of `evaluationAt` are identity isomorphisms, while its map on modifications is component
evaluation. -/

/- Proof strategy: unfold `app` and the mapped counit, then use the strict computation API of
`evaluationAt`. -/

/- Proof strategy: rewrite with `app.unit` and
`Pseudofunctor.StrongTrans.isoApp.hom`. -/

/- Proof strategy: rewrite with `app.unit` and
`Pseudofunctor.StrongTrans.isoApp.inv`. -/

/- Proof strategy: rewrite with `app.counit` and
`Pseudofunctor.StrongTrans.isoApp.hom`. -/

/- Proof strategy: rewrite with `app.counit` and
`Pseudofunctor.StrongTrans.isoApp.inv`. -/

/- Proof strategy: unfold `app` and apply
`StrictPseudofunctor.mapEquivalence.toAdjunction`. -/

/- Proof strategy: extensionality; use `app.hom`, `app.inv`, `app.unit`, and `app.counit`,
then reduce pointwise evaluation of identity strong transformations and modifications. -/

/- Proof strategy: extensionality and the pointwise formulas for the forward and inverse
transformations, unit, and counit. -/

/- Proof strategy: extensionality; evaluate the composite strong transformations and the
canonical composite unit and counit componentwise. -/

/- Data audit (mathlib 4.32): `Bicategory.Equivalence.app` uses the explicit
`StrictPseudofunctor.mapEquivalence` owner. Its forward and inverse morphisms are the two strong
transformation components, and both directions of its unit and counit are the corresponding
modification components. Any `sorryAx` is confined to triangle and compatibility proofs. -/

end Bicategory.Equivalence

end CategoryTheory
