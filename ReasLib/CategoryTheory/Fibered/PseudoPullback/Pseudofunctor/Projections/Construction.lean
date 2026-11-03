/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Fibered.PseudoPullback.Pseudofunctor.Projections.Naturality
import Mathlib.Tactic.CrossRefAttribute

/-!
# Projection transformations for the explicit pseudo-pullback pseudofunctor

The canonical strong transformations to the left- and right-endpoint projections.
-/

@[expose] public section

open CategoryTheory
open CategoryTheory.Limits
open scoped Bicategory Pseudofunctor.StrongTrans

universe u v w vB

namespace CategoryTheory

namespace BasedCategory

variable {C : Type u} [Category.{v} C]

namespace PseudoPullback

noncomputable section

/- Data and axiom audit (mathlib 4.32):

`pseudofunctor.fst` and `pseudofunctor.snd` reuse the explicit projection maps and comparison
isomorphisms. Their non-Prop fields therefore contain no new choice or placeholder data.
`#print axioms` may report `sorryAx` only through the Prop-valued naturality, identity, and
composition coherence fields deferred in this statement-stage file. -/

end

end PseudoPullback

end BasedCategory

end CategoryTheory
