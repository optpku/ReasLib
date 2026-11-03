/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Copower.DeltaOne.Contraction
import StacksCheckRecall

/-!
@stack 019O

# Source-facing bridge for Lemma 14.26.8

The endpoint maps and contractions of the simplicial copower cylinder are owned by the neutral
`SimplicialObject.copower.deltaOne` API. Its construction factors through the reusable
`SSet.deltaOne.max.homotopy` and `SSet.deltaOne.min.homotopy` data.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Simplicial

noncomputable section

universe u v

namespace CategoryTheory.SimplicialObject

variable {C : Type u} [Category.{v} C] [HasFiniteCoproducts C]
variable (U : SimplicialObject C)

/- Lemma 14.26.8 (1): the zero endpoint is a section of the simplicial-cylinder projection. -/

/- Lemma 14.26.8 (2): the one endpoint is also a section of the simplicial-cylinder projection. -/

/- Lemma 14.26.8 (3): the cylinder identity is homotopic to projection followed by the zero
endpoint. -/

/- Lemma 14.26.8 (4): the cylinder identity is homotopic to projection followed by the one
endpoint. -/

/- Structured companion: the projection has a canonical split-epi structure, selected at the
zero endpoint. -/

/- Structured companion: either endpoint exhibits the cylinder projection as a simplicial
homotopy equivalence. -/
variable (i : Fin 2)

end CategoryTheory.SimplicialObject
