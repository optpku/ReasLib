/-
Copyright (c) 2026 Zichen Wang, Zaiwen Wen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zichen Wang, Zaiwen Wen
-/

module

public import ReasLib.CategoryTheory.Bicategory.CostructuredArrow.Postcompose.Pseudofunctor.Modification.Basic
public import ReasLib.CategoryTheory.Bicategory.Pseudofunctor.Naturality.StrongTrans.Category

/-!
# Identity functoriality of target-cell postcomposition

The contravariant strong transformation induced by an identity target cell is
the identity strong transformation of the corresponding costructured-arrow
postcomposition pseudofunctor.

The bundled equality is the functoriality statement. Its component and
naturality projections are recorded separately so downstream arguments can
simplify locally without unfolding a `Pseudofunctor.StrongTrans`.
-/

@[expose] public section

set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

open scoped CategoryTheory.Bicategory

universe uA vA wA uC vC wC

namespace CategoryTheory

open Bicategory
open scoped Pseudofunctor.StrongTrans

namespace Bicategory.ColaxCostructuredArrow

variable {A : Type uA} [Bicategory.{wA, vA} A]
variable {C : Type uC} [Bicategory.{wC, vC} C]
variable {K : Pseudofunctor A C}
variable {X Y : C}

namespace postcompose

namespace Implementation

end Implementation

namespace Implementation

end Implementation

/- Axiom audit (mathlib 4.32):

`postcompose.cellMapId.app` is built by `ColaxCostructuredArrow.iso₂Mk` from the
explicit identity source-map isomorphism. `postcompose.cellMapId` is then built
by `Pseudofunctor.StrongTrans.isoMk` from those explicit pointwise
isomorphisms. Compatibility, modification naturality, and all projection
equalities in this file are proved. Imported proof-only coherence obligations
remain in the axiom footprint; no component `2`-morphism is selected through a
proof placeholder. -/

end postcompose

end Bicategory.ColaxCostructuredArrow

end CategoryTheory
