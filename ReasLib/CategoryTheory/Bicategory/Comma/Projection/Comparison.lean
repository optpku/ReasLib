/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import Mathlib.CategoryTheory.Bicategory.NaturalTransformation.Lax
public import ReasLib.CategoryTheory.Bicategory.Comma.Projection.Endpoint

@[expose] public section

/-!
# Universal colax comma comparison

This leaf exposes the oplax comparison between the two endpoint projections of
a colax comma bicategory.
-/

universe wA vA uA wB vB uB wC vC uC

namespace CategoryTheory

open Bicategory
open scoped Bicategory

namespace Bicategory

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {B : Type uB} [Bicategory.{wB, vB} B]
variable {C : Type uC} [Bicategory.{wC, vC} C]

namespace ColaxComma

variable {F : A ⥤ᵖ C} {G : B ⥤ᵖ C}

section ComparisonImplementation

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace Implementation

/- Implementation boundary: coherence of the universal oplax comparison is stored only to build
comparison; its app and naturality cells are exposed semantically below. -/

/- Proof strategy: unfold the projection pseudofunctors and `comparison`; this is exactly the
stored compatibility equation `η.w`. -/

/- Proof strategy: use the public identity-cell computation and the projection identity comparisons; unit coherence
identifies the two canonical pastings. -/

/- Proof strategy: rewrite with `comp_cell f g` and both projection composition comparisons, then reassociate
using pseudofunctor composition coherence. -/

end Implementation

/- Proof strategy: unfold comparison and read its app field. -/

/- Proof strategy: unfold comparison and read its naturality field. -/

end ComparisonImplementation

end ColaxComma
end Bicategory
end CategoryTheory
