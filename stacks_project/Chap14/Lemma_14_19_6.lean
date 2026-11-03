/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Extension.Construction
public import ReasLib.AlgebraicTopology.SimplicialObject.Truncated.Matching.Extension.PartialRightAdjoint
import StacksCheckRecall

/-!
@stack 0187

# Lemma 14.19.6 compatibility facade

The construction and its partial-adjoint consequence are owned by the matching-family API in
ReasLib.  Writing the source truncation level as `n + 1` records its positivity without carrying
an otherwise unused inequality parameter.
-/

@[expose] public section

open CategoryTheory Opposite
open SimplexCategory.Truncated
open SimplicialObject.Truncated.matching
open scoped Simplicial SimplexCategory.Truncated

universe v u

namespace CategoryTheory

variable {C : Type u} [Category.{v} C]
variable (n : ℕ) (U : SimplicialObject.Truncated C (n + 1)) (U_succ : C)

variable (V : SimplicialObject.Truncated C ((n + 1) + 1))

variable (f :
  (SimplicialObject.Truncated.trunc C ((n + 1) + 1) (n + 1)).obj V ⟶ U)

/- Lemma 14.19.6 (1): a representing object for the next matching families of a positive-degree
truncated simplicial object admits a one-step extension with that object as its new top term. -/

/- Any chosen extension exposes the bundled old-part comparison used by the universal property. -/

/- Lemma 14.19.6 (2): the extension represents morphisms from one-step truncated objects,
which is the stated right-adjoint universal property. -/

/- Lemma 14.19.6 (2): the represented Hom equivalence is restriction followed by the
comparison with `U`. -/

/- The inverse Hom equivalence reconstructs the unique extension whose restriction is the
prescribed morphism. -/

/- The same hypothesis gives an object in the source of mathlib's canonical partial right
adjoint to one-step truncation. -/

/- Its property is the corresponding partial-right-adjoint definedness statement. -/

/- Any one-step extension is canonically isomorphic to the object selected by that partial right
adjoint. -/

/- The comparison is characterized by its action on the universal element. -/

/- The inverse comparison has the symmetric universal-element formula. -/

end CategoryTheory
